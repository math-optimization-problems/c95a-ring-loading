module


public import C95.Sec1_TwoRefs

/-
Derived from Jing Qian, C95 (2026), revision 0e56915.
MIT license, reproduced in LICENSE.
Numerical calibration (Q = 45, 56/45 bound) and downstream adaptations belong to this development.
-/


@[expose] public section
noncomputable section

namespace C95

def Label (t : ℝ) : Prop := 2 ≤ |t| ∧ |t| ≤ Qval - 2

def ValidCap (U : ℝ) : Prop := Qval - 8 ≤ U ∧ U ≤ Qval - 2

abbrev U_short := Qval - 2

theorem short_valid : ValidCap U_short := ⟨by unfold U_short; linarith, le_rfl⟩

def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

variable {t s : ℝ}

theorem Label.cases (h : Label t) : (2 ≤ t ∧ t ≤ Qval - 2) ∨
    (t ≤ -2 ∧ -(Qval - 2) ≤ t) := by
  rcases le_total 0 t with ht | ht
  · left; simpa [Label, abs_of_nonneg ht] using h
  · rw [Label, abs_of_nonpos ht] at h
    right; constructor <;> linarith

theorem Label.dist (ht : Label t) (hs : Label s) : |t - s| ≤ Hval := by
  linarith [abs_sub t s, ht.2, hs.2]

theorem Label.direction (h : Label t) (hs : |s| ≤ |t|) : 0 ≤ t * (t - s) := by
  rcases h.cases with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hs
    exact mul_nonneg (by linarith) (by linarith [le_abs_self s])
  · rw [abs_of_nonpos (by linarith : t ≤ 0)] at hs
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [neg_le_abs s])

theorem opposite_direction (h : t * s ≤ 0) : 0 ≤ t * (t - s) := by nlinarith [sq_nonneg t]

namespace TwoRefContext

variable (C : TwoRefContext)
variable {i : ℕ} {U b p q x y z : ℝ}

def Phi (z : ℝ) : ℝ := hval - |(|z| - C.R)|

theorem phi_eq_min (z : ℝ) :
    C.Phi z = min (|z| - C.r) (Hval - C.f - |z|) := by
  unfold Phi r f
  rcases le_total C.R |z| with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]
    linarith

theorem phi_lipschitz (x y : ℝ) : |C.Phi x - C.Phi y| ≤ |x - y| := by
  rw [Phi, Phi, sub_sub_sub_cancel_left, abs_sub_comm]
  apply le_trans (abs_abs_sub_abs_le _ _)
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le _ _

theorem last_step (b : Bool) :
    C.lastRow.step b = -C.w + (if b then C.R else -C.R) := by
  cases b <;> simp [w, R, Row.mid, Row.size] <;> ring

private theorem minimizing_step (s y : ℝ) :
    ∃ bit, |C.w + s + y + C.lastRow.step bit| = |(|s + y| - C.R)| := by
  rcases le_total 0 (s+y) with h | h
  · refine ⟨false, ?_⟩
    rw [C.last_step, abs_of_nonneg h]
    simp only [Bool.false_eq_true, ite_false]
    congr 1
    ring
  · refine ⟨true, ?_⟩
    rw [C.last_step, abs_of_nonpos h, ← abs_neg (-(s+y) - C.R)]
    simp only [ite_true]
    congr 1
    ring

theorem splice_two_bridges {a d e : List Row} (he : C.body = a ++ d ++ e)
    (ha : Bridge a (C.w + s) p) (hd : Bridge d q x) (hc : Strip e z y) :
    C.Phi (s + y) < |p - q| + |x - z| := by
  obtain ⟨bit, hb⟩ := C.minimizing_step s y
  obtain ⟨u, hu⟩ := two_join_cost_bridges ha hd hc C.lastRow bit
  rw [hb, ← he] at hu
  obtain ⟨bs, hl, hw⟩ := centered_iff.mp ⟨u, hu⟩
  have h := noCheap_iff_cost.mp C.no_cheap_word bs hl
  unfold Phi
  linarith

theorem splice_two {a d e : List Row} (he : C.body = a ++ d ++ e)
    (ha : Bridge a (C.w + s) p) (hd : Strip d q x) (hc : Strip e z y) :
    C.Phi (s + y) < |p - q| + |x - z| :=
  C.splice_two_bridges he ha hd.bridge hc

theorem splice_one {a d : List Row} (he : C.body = a ++ d)
    (ha : Bridge a (C.w + s) p) (hd : Strip d q y) : C.Phi (s + y) < |p - q| := by
  simpa using C.splice_two (a := a) (d := d) (e := []) (by simpa using he)
    ha hd (Run.nil hd.2)

abbrev Prefix (i : ℕ) (s p : ℝ) := Strip (C.body.take i) (C.w + s) p
abbrev Bridged (i : ℕ) (s p : ℝ) := Bridge (C.body.take i) (C.w + s) p
abbrev Suffix (i : ℕ) (q y : ℝ) := Strip (C.body.drop i) q y

theorem splice (hp : C.Bridged i s p) (hq : C.Suffix i q y) :
    C.Phi (s + y) < |p - q| :=
  C.splice_one (List.take_append_drop i C.body).symm hp hq

theorem bridge_step (hi : i < C.n) (hp : C.Prefix i t p) (bit : Bool) :
    C.Bridged (i+1) t (p + C.body[i].step bit) := by
  unfold Bridged
  rw [List.take_succ_eq_append_getElem hi]
  exact hp.reach _ bit

theorem prefix_step (hi : i < C.n) (hp : C.Prefix i t p) {bit : Bool}
    (h : C.body[i].Legal p bit) : C.Prefix (i+1) t (p + C.body[i].step bit) :=
  ⟨(C.bridge_step hi hp bit).2, h⟩

theorem endpoint_alternative (h : Strip C.body (C.w + s) y) :
    |s + y| < C.r ∨ Hval - C.f < |s + y| := by
  have he := C.splice_one (a := []) (d := C.body) (by simp)
    (Run.nil h.start).bridge h
  rw [sub_self, abs_zero, phi_eq_min, min_lt_iff] at he
  rcases he with he | he
  · left; linarith
  · right; linarith


def own (t : ℝ) : StripPath C.body := if 0 < t then C.P_neg else C.P_pos
def A (t : ℝ) := if 0 < t then C.P_neg C.n + Hval else Hval - C.P_pos C.n
def offset (t : ℝ) := C.own t 0 - C.w
def gap (i : ℕ) (t p : ℝ) := |p - C.own t i|

theorem offset_lt (t : ℝ) : |C.offset t| < 2 := by
  unfold offset own
  split
  · exact C.start_neg
  · exact C.start_pos

theorem own_prefix (t : ℝ) (hi : i ≤ C.n) : C.Prefix i (C.offset t) (C.own t i) := by
  unfold Prefix offset
  rw [add_sub_cancel]
  exact (C.own t).take i hi

theorem A_bounds (t : ℝ) : 0 ≤ C.A t ∧ C.A t < 2 * C.f := by
  unfold A
  split
  · have h : C.P_neg C.n < -Hval + 2 * C.f := C.end_neg
    constructor <;> linarith [(C.P_neg.mem C.n le_rfl).bounds]
  · have h : Hval - 2 * C.f < C.P_pos C.n := C.end_pos
    constructor <;> linarith [(C.P_pos.mem C.n le_rfl).bounds]

theorem start_mem (ht : Label t) : InStrip (C.w + t) := by
  have h : |C.w| ≤ C.R := C.lastRow.abs_mid
  have hr : |C.R - Qval| < 1 := C.near
  exact (abs_add_le _ _).trans (by linarith [ht.2, (abs_lt.mp hr).2])

theorem own_end (ht : Label t) : |t + C.own t C.n| = Hval - |t| - C.A t := by
  have ha : C.A t < 4 := by linarith [(C.A_bounds t).2, C.f_lt]
  rcases ht.cases with h | h
  · have h' : 0 < t := by linarith
    simp only [own, A, ite_eq_left h', abs_of_pos h'] at ha ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · have h' : t < 0 := by linarith
    simp only [own, A, ite_eq_right h'.not_gt, abs_of_neg h'] at ha ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

theorem own_second (ht : Label t) :
    Qval - 2 < Hval - |t| - C.A t - C.r := by
  linarith [ht.2, (C.A_bounds t).2, C.f_add_r, C.f_lt]

theorem own_gap (hi : i ≤ C.n) (ht : Label t) (hp : C.Bridged i t p) :
    min (|t| + C.A t - C.f) (Hval - |t| - C.A t - C.r) < C.gap i t p ∧
    |t| - 2 ≤ min (|t| + C.A t - C.f) (Hval - |t| - C.A t - C.r) := by
  have h := C.splice hp ((C.own t).drop i hi)
  rw [phi_eq_min, C.own_end ht, min_comm, show Hval - C.f - (Hval - |t| - C.A t) =
    |t| + C.A t - C.f by ring] at h
  exact ⟨h, le_min (by linarith [(C.A_bounds t).1, C.f_lt])
    (by linarith [ht.2, C.own_second ht])⟩

def U_main := min (Qval - 4) (qval - 2 * C.r)
def kappa (U t : ℝ) := min (|t| + C.A t - C.f) U

theorem main_valid : ValidCap C.U_main := by
  unfold ValidCap U_main
  exact ⟨le_min (by linarith) (by linarith [C.r_lt]), min_le_of_left_le (by linarith)⟩

theorem gap_gt_kappa (hi : i ≤ C.n) (ht : Label t) (hu : ValidCap U)
    (hp : C.Bridged i t p) : C.kappa U t < C.gap i t p :=
  lt_of_le_of_lt (min_le_min le_rfl (hu.2.trans (C.own_second ht).le))
    (C.own_gap hi ht hp).1

theorem kappa_bounds (ht : Label t) (hu : ValidCap U) :
    0 < C.kappa U t ∧ |t| - 6 ≤ C.kappa U t ∧ C.kappa U t ≤ |t| + 2 := by
  have hf := C.f_lt
  have ha := C.A_bounds t
  have hlo := hu.1
  have h := ht.1
  have h' := ht.2
  exact ⟨lt_min (by linarith) (by linarith), le_min (by linarith) (by linarith),
    min_le_of_left_le (by linarith)⟩

theorem kappa_inner (h : |t| ≤ Qval - 10) :
    C.kappa C.U_main t = |t| + C.A t - C.f :=
  min_eq_left (by linarith [(C.A_bounds t).2, C.f_lt, C.main_valid.1])

def Controlled (U : ℝ) (i : ℕ) (t p : ℝ) : Prop := C.gap i t p ≤ Nval - C.kappa U t

theorem initial_gap (t : ℝ) : C.gap 0 t (C.w + t) < |t| + 2 := by
  rw [gap, show C.w + t - C.own t 0 = t - C.offset t by unfold offset; ring]
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith [C.offset_lt t])

theorem initial_control (ht : Label t) (hu : ValidCap U) :
    C.Controlled U 0 t (C.w + t) := by
  unfold Controlled
  linarith [C.initial_gap t, ht.2, (C.kappa_bounds ht hu).2.2]


def refBit (t : ℝ) (i : ℕ) (hi : i < C.n) : Bool :=
  Classical.choose ((C.own t).step i hi)

theorem ref_step (t : ℝ) (hi : i < C.n) :
    C.own t (i+1) = C.own t i + C.body[i].step (C.refBit t i hi) :=
  Classical.choose_spec ((C.own t).step i hi)

theorem ref_legal (t : ℝ) (hi : i < C.n) :
    C.body[i].Legal (C.own t i) (C.refBit t i hi) := by
  rw [Row.Legal, ← C.ref_step t hi]
  exact (C.own t).mem _ hi

theorem same_gap (t p : ℝ) (hi : i < C.n) :
    C.gap (i+1) t (p + C.body[i].step (C.refBit t i hi)) = C.gap i t p := by
  rw [gap, gap, C.ref_step t hi, add_sub_add_right_eq_sub]

theorem outward {K : ℝ} (hi : i < C.n) (hl : K < C.gap i t p)
    (hc : C.gap i t p ≤ Nval - K) (bit : Bool)
    (hv : Nval - K < C.gap (i+1) t (p + C.body[i].step bit)) :
    C.refBit t i hi = (!bit) ∧
    (if bit then C.own t i < p else p < C.own t i) ∧
    C.gap (i+1) t (p + C.body[i].step bit) = C.gap i t p + C.body[i].size := by
  have hd := (C.size_bounds i hi).2
  have ne : bit ≠ C.refBit t i hi := by
    rintro rfl
    rw [C.same_gap] at hv
    exact hv.not_ge hc
  have he : C.refBit t i hi = (!bit) := by
    cases bit <;> cases h : C.refBit t i hi <;> simp_all only [Bool.not_true, Bool.not_false]
  refine ⟨he, ?_⟩
  rw [gap, C.ref_step t hi, he] at hv ⊢
  unfold gap at hl hc ⊢
  rw [abs_le] at hc
  rw [lt_abs] at hl hv
  unfold Row.size at hd ⊢
  cases bit <;> simp only [Bool.not_false, Bool.not_true, Row.step_up, Row.step_down,
    Bool.false_eq_true, ite_false, ite_true] at hv ⊢
  · have h : p < C.own t i := by
      by_contra! he'
      rcases hl with hl | hl <;> rcases hv with hv | hv <;> linarith [C.body[i].hu, C.body[i].hv]
    refine ⟨h, ?_⟩
    rw [abs_of_nonpos (by linarith [C.body[i].hu, C.body[i].hv]),
        abs_of_nonpos (by linarith)]
    ring
  · have h : C.own t i < p := by
      by_contra! he'
      rcases hl with hl | hl <;> rcases hv with hv | hv <;> linarith [C.body[i].hu, C.body[i].hv]
    refine ⟨h, ?_⟩
    rw [abs_of_nonneg (by linarith [C.body[i].hu, C.body[i].hv]),
        abs_of_nonneg (by linarith)]
    ring

theorem follow_step {K : ℝ} (hi : i < C.n) (hp : InStrip p)
    (hl : K < C.gap i t p) (hc : C.gap i t p ≤ Nval - K) :
    ∃ bit, C.body[i].Legal p bit ∧
      (C.body[i].Legal p (C.refBit t i hi) → bit = C.refBit t i hi) ∧
      C.gap (i+1) t (p + C.body[i].step bit) ≤ Nval - K := by
  by_cases h : C.body[i].Legal p (C.refBit t i hi)
  · exact ⟨_, h, fun _ => rfl, by rwa [C.same_gap]⟩
  have hd := (C.size_bounds i hi).2
  unfold Row.size at hd
  have hr := C.ref_legal t hi
  have hm := (C.own t).mem i hi.le
  cases e : C.refBit t i hi
  · rw [e, Row.legal_down hp] at h
    rw [e, Row.legal_down hm] at hr
    refine ⟨true, (Row.legal_up hp).mpr (by linarith), fun h' => False.elim
      (h ((Row.legal_down hp).mp h')), ?_⟩
    by_contra! hv
    have hg : C.own t i < p := (C.outward hi hl hc true hv).2.1
    linarith
  · rw [e, Row.legal_up hp] at h
    rw [e, Row.legal_up hm] at hr
    refine ⟨false, (Row.legal_down hp).mpr (by linarith), fun h' => False.elim
      (h ((Row.legal_up hp).mp h')), ?_⟩
    by_contra! hv
    have hg : p < C.own t i := (C.outward hi hl hc false hv).2.1
    linarith

structure Following (K t : ℝ) (i : ℕ) (p : ℝ) (X : ℕ → ℝ) : Prop where
  start : X i = p
  mem : ∀ j, i ≤ j → j ≤ C.n → InStrip (X j)
  bound : ∀ j, i ≤ j → j ≤ C.n → C.gap j t (X j) ≤ Nval - K
  step : ∀ j, i ≤ j → ∀ hj : j < C.n, ∃ bit,
    X (j+1) = X j + C.body[j].step bit ∧
    (C.body[j].Legal (X j) (C.refBit t j hj) → bit = C.refBit t j hj)

theorem follow_until_end {K : ℝ} (hi : i ≤ C.n) (ht : Label t) (hu : ValidCap U)
    (hK : K ≤ C.kappa U t) (hp : C.Prefix i t p) (hc : C.gap i t p ≤ Nval - K) :
    ∃ X, C.Following K t i p X ∧ C.Suffix i p (X C.n) := by
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    refine ⟨fun _ => p, ⟨rfl, fun _ _ _ => hp.2, ?_, ?_⟩, ?_⟩
    · intro j hj hj'
      rw [le_antisymm hj' hj]
      exact hc
    · intro j hj hj'; omega
    · unfold Suffix n
      rw [List.drop_length]
      exact .nil hp.2
  | of_succ i hi ih =>
    have hl := lt_of_le_of_lt hK (C.gap_gt_kappa hi.le ht hu hp.bridge)
    obtain ⟨bit, hlegal, hsame, hc'⟩ := C.follow_step hi hp.2 hl hc
    obtain ⟨X, hX, htail⟩ := ih (C.prefix_step hi hp hlegal) hc'
    let Y (j : ℕ) := if j = i then p else X j
    have ye : Y i = p := by simp [Y]
    have yt {j : ℕ} (h : i < j) : Y j = X j := by simp [Y, h.ne']
    refine ⟨Y, ⟨ye, ?_, ?_, ?_⟩, ?_⟩
    · intro j hj hj'
      rcases hj.eq_or_lt with rfl | h
      · rw [ye]; exact hp.2
      · rw [yt h]; exact hX.mem _ h hj'
    · intro j hj hj'
      rcases hj.eq_or_lt with rfl | h
      · rw [ye]; exact hc
      · rw [yt h]; exact hX.bound _ h hj'
    · intro j hj hj'
      rcases hj.eq_or_lt with rfl | h
      · rw [ye, yt (Nat.lt_succ_self _)]
        exact ⟨_, hX.start, hsame⟩
      · rw [yt h, yt (by omega : i < j + 1)]
        exact hX.step _ h hj'
    · unfold Suffix
      rw [List.drop_eq_getElem_cons hi, yt hi]
      exact Run.cons hp.2 bit htail

theorem controlled_continuation (hi : i ≤ C.n) (ht : Label t) (hu : ValidCap U)
    (hp : C.Prefix i t p) (hc : C.Controlled U i t p) :
    ∃ y, C.Suffix i p y ∧ C.Controlled U C.n t y := by
  obtain ⟨X, hX, h⟩ := C.follow_until_end hi ht hu le_rfl hp hc
  exact ⟨_, h, hX.bound _ hi le_rfl⟩


def Accurate (t y b : ℝ) : Prop :=
  |t + y| ≤ b ∨ |sgn t * (t + y) - Hval| ≤ b

theorem accurate_iff (ht : Label t) :
    Accurate t y b ↔ |y - (-t)| ≤ b ∨ |y - (sgn t * Hval - t)| ≤ b := by
  rw [Accurate, sub_neg_eq_add, add_comm y t, show y - (sgn t * Hval - t) = y + t - sgn t * Hval by ring]
  rcases ht.cases with h | h
  · have ht' : 0 < t := by linarith
    simp only [sgn, ite_eq_left ht', one_mul, add_comm y t]
  · have ht' : t < 0 := by linarith
    simp only [sgn, ite_eq_right ht'.not_gt, ite_eq_left ht', neg_one_mul]
    rw [← abs_neg (-(t + y) - Hval), show -(-(t + y) - Hval) = y + t - -Hval by ring]

def Budget (U t b : ℝ) := 2 ≤ b ∧ |t| + C.A t - C.kappa U t ≤ b

theorem short_budget (ht : Label t) : C.Budget U_short t 4 := by
  have h := C.A_bounds t
  rw [Budget, kappa, sub_le_comm, le_min_iff]
  unfold U_short
  exact ⟨by linarith, by linarith [C.f_lt], by linarith [C.f_lt, ht.2]⟩

theorem main_budget (ht : Label t) : C.Budget C.U_main t 6 := by
  have h := C.A_bounds t
  rw [Budget, kappa, U_main, sub_le_comm, le_min_iff, le_min_iff]
  refine ⟨by linarith, ?_, ?_, ?_⟩ <;> linarith [C.f_lt, ht.2, C.f_add_r]

theorem inner_budget (ht : |t| ≤ Qval - 10) : C.Budget C.U_main t 2 := by
  rw [Budget, C.kappa_inner ht]
  exact ⟨le_rfl, by linarith [C.f_lt]⟩

theorem outer_accuracy {K : ℝ} (ht : Label t) (hy : InStrip y)
    (hc : C.gap C.n t y ≤ Nval - K) (ho : Hval - C.f < |t + y|) :
    -C.f < sgn t * (t + y) - Hval ∧ sgn t * (t + y) - Hval ≤ |t| + C.A t - K := by
  rw [gap, abs_le] at hc
  rw [lt_abs] at ho
  have hb := hy.bounds
  have hf := C.f_lt
  rcases ht.cases with h | h
  · have ht' : 0 < t := by linarith
    simp only [sgn, A, own, ite_eq_left ht', one_mul, abs_of_pos ht'] at hc ⊢
    rcases ho with ho | ho <;> constructor <;> linarith
  · have ht' : t < 0 := by linarith
    simp only [sgn, A, own, ite_eq_right ht'.not_gt, ite_eq_left ht', neg_one_mul,
      abs_of_neg ht'] at hc ⊢
    rcases ho with ho | ho <;> constructor <;> linarith

theorem accurate_end {K : ℝ} (ht : Label t) (h : Strip C.body (C.w + t) y)
    (hc : C.gap C.n t y ≤ Nval - K) (hb : 2 ≤ b) (he : |t| + C.A t - K ≤ b) :
    Accurate t y b := by
  rcases C.endpoint_alternative h with hc' | ho
  · exact .inl (by linarith [C.r_lt])
  · have ho' := C.outer_accuracy ht h.2 hc ho
    exact .inr (abs_le.mpr ⟨by linarith [C.f_lt], by linarith⟩)

theorem accurate_suffix (hi : i ≤ C.n) (ht : Label t) (hu : ValidCap U)
    (hp : C.Prefix i t p) (hc : C.Controlled U i t p) (hb : C.Budget U t b) :
    ∃ y, C.Suffix i p y ∧ Accurate t y b := by
  obtain ⟨y, h, he⟩ := C.controlled_continuation hi ht hu hp hc
  exact ⟨y, h, C.accurate_end ht (by simpa using hp.append h) he hb.1 hb.2⟩


theorem phi_lower {d : ℝ} (h : d ≤ |z|) (h' : d ≤ Hval - |z|) :
    d - 2 ≤ C.Phi z := by
  rw [phi_eq_min, le_min_iff]
  constructor <;> linarith [C.f_lt, C.r_lt]

theorem central_test (hd : |t - s| ≤ Hval) (hy : |t + y| ≤ b) :
    rho (t - s) - b - 2 ≤ C.Phi (s + y) := by
  have e : |s - t| = |t - s| := abs_sub_comm _ _
  have h := C.phi_lower (z := s - t) (d := rho (t - s))
    (by rw [e]; exact rho_le_abs _) (by rw [e, rho_eq_min hd]; exact min_le_right _ _)
  have hl := (abs_le.mp (C.phi_lipschitz (s + y) (s - t))).1
  rw [show s + y - (s - t) = t + y by ring] at hl
  linarith

theorem outer_test (ht : Label t) (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s))
    (hy : |sgn t * (t + y) - Hval| ≤ b) : rho (t - s) - b - 2 ≤ C.Phi (s + y) := by
  let z := s - t + sgn t * Hval
  have hz : |z| = Hval - |t - s| ∧ |s + y - z| ≤ b := by
    rcases ht.cases with h | h
    · have ht' : 0 < t := by linarith
      have h₀ : 0 ≤ t - s := nonneg_of_mul_nonneg_right hdir ht'
      simp only [z, sgn, ite_eq_left ht', one_mul, abs_of_nonneg h₀] at hy hd ⊢
      exact ⟨by rw [abs_of_nonneg (by linarith)]; ring,
        by rw [show s + y - (s - t + Hval) = t + y - Hval by ring]; exact hy⟩
    · have ht' : t < 0 := by linarith
      have h₀ : t - s ≤ 0 := by
        by_contra! hpos
        exact (mul_neg_of_neg_of_pos ht' hpos).not_ge hdir
      simp only [z, sgn, ite_eq_right ht'.not_gt, ite_eq_left ht', neg_one_mul,
        abs_of_nonpos h₀] at hy hd ⊢
      exact ⟨by rw [abs_of_nonpos (by linarith)]; ring,
        by rw [show s + y - (s - t + -Hval) = -(-(t+y)-Hval) by ring, abs_neg]; exact hy⟩
  have h := C.phi_lower (z := z) (d := rho (t - s))
    (by rw [hz.1, rho_eq_min hd]; exact min_le_right _ _)
    (by rw [hz.1]; linarith [rho_le_abs (t-s)])
  linarith [(abs_le.mp (C.phi_lipschitz (s + y) z)).1, hz.2]

theorem suffix_test (ht : Label t) (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s))
    (hp : C.Bridged i s p) (hq : C.Suffix i q y) (hy : Accurate t y b) :
    rho (t - s) - b - 2 < |p - q| := by
  rcases hy with hy | hy
  · exact (C.central_test hd hy).trans_lt (C.splice hp hq)
  · exact (C.outer_test ht hd hdir hy).trans_lt (C.splice hp hq)

theorem central_suffix (hd : |t - s| ≤ Hval)
    (hp : C.Bridged i s p) (hq : C.Suffix i q y) (hy : |t + y| < C.r) :
    rho (t - s) - 4 < |p - q| := by
  linarith [C.central_test hd (show |t + y| ≤ 2 by linarith [C.r_lt]), C.splice hp hq]

theorem central_suffix_q (hd : |t - s| = qval)
    (hp : C.Bridged i s p) (hq : C.Suffix i q y) (hy : |t + y| < C.r) :
    qval - 2 * C.r < |p - q| := by
  have h := C.splice hp hq
  have ha := abs_abs_sub_abs_le (s + y) (s - t)
  rw [show s + y - (s - t) = t + y by ring, abs_sub_comm s t, hd, abs_le] at ha
  rw [phi_eq_min, min_lt_iff] at h
  rcases h with h | h <;> linarith [C.f_add_r, C.r_pos]

theorem lower_separation (hi : i ≤ C.n) (ht : Label t) (hu : ValidCap U)
    (hq : C.Prefix i t q) (hc : C.Controlled U i t q) (hb : C.Budget U t b)
    (hp : C.Bridged i s p) (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s)) :
    rho (t - s) - (b + 2) < |p - q| := by
  obtain ⟨y, hy, ha⟩ := C.accurate_suffix hi ht hu hq hc hb
  rw [← sub_sub]
  exact C.suffix_test ht hd hdir hp hy ha

theorem pair_lower (hi : i ≤ C.n) (ht : Label t) (hs : Label s) (hu : ValidCap U)
    (hq : C.Prefix i t q) (hc : C.Controlled U i t q) (hb : C.Budget U t b)
    (hp : C.Prefix i s p) (hc' : C.Controlled U i s p) (hb' : C.Budget U s b) :
    rho (t - s) - (b + 2) < |p - q| := by
  rcases le_total |s| |t| with h | h
  · exact C.lower_separation hi ht hu hq hc hb hp.bridge (ht.dist hs) (ht.direction h)
  · rw [rho_sub_comm, abs_sub_comm p q]
    exact C.lower_separation hi hs hu hp hc' hb' hq.bridge (hs.dist ht) (hs.direction h)


def Can (U : ℝ) (i : ℕ) (hi : i < C.n) (t p : ℝ) (bit : Bool) : Prop :=
  C.body[i].Legal p bit ∧ C.Controlled U (i+1) t (p + C.body[i].step bit)

structure Track (U : ℝ) (i : ℕ) (t p : ℝ) : Prop where
  label : Label t
  path : C.Prefix i t p
  control : C.Controlled U i t p

theorem can_move (hi : i < C.n) (hu : ValidCap U) (hp : C.Track U i t p) :
    ∃ bit, C.Can U i hi t p bit := by
  obtain ⟨b, h, _, he⟩ := C.follow_step hi hp.path.2
    (C.gap_gt_kappa hi.le hp.label hu hp.path.bridge) hp.control
  exact ⟨b, h, he⟩

theorem move_track (hi : i < C.n) (hp : C.Track U i t p) {bit : Bool}
    (hb : C.Can U i hi t p bit) : C.Track U (i+1) t (p + C.body[i].step bit) :=
  ⟨hp.label, C.prefix_step hi hp.path hb.1, hb.2⟩

theorem violation (hi : i < C.n) (hu : ValidCap U) (hp : C.Track U i t p)
    {bit : Bool} (hl : C.body[i].Legal p bit) (h : ¬ C.Can U i hi t p bit) :
    C.refBit t i hi = (!bit) ∧ (if bit then C.own t i < p else p < C.own t i) ∧
    Nval - C.kappa U t < C.gap i t p + C.body[i].size := by
  have hv : Nval - C.kappa U t < C.gap (i+1) t (p + C.body[i].step bit) :=
    lt_of_not_ge (fun hc => h ⟨hl, hc⟩)
  obtain ⟨he, hs, hg⟩ := C.outward hi (C.gap_gt_kappa hi.le hp.label hu hp.path.bridge)
    hp.control bit hv
  exact ⟨he, hs, hg ▸ hv⟩

theorem compatible (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hq : C.Track U i s q) (hle : p ≤ q) :
    C.Can U i hi t p true ∨ C.Can U i hi s q false := by
  by_contra! h
  have hup : C.body[i].Legal q true := by
    obtain ⟨_ | _, h'⟩ := C.can_move hi hu hq
    · exact (h.2 h').elim
    · exact h'.1
  have hdown : C.body[i].Legal p false := by
    obtain ⟨_ | _, h'⟩ := C.can_move hi hu hp
    · exact h'.1
    · exact (h.1 h').elim
  have hl₁ := (Row.legal_up hp.path.2).mpr (hle.trans ((Row.legal_up hq.path.2).mp hup))
  have hl₂ := (Row.legal_down hq.path.2).mpr
    (((Row.legal_down hp.path.2).mp hdown).trans hle)
  obtain ⟨e₁, h₁, g₁⟩ := C.violation hi hu hp hl₁ h.1
  obtain ⟨e₂, h₂, g₂⟩ := C.violation hi hu hq hl₂ h.2
  change C.own t i < p at h₁
  change q < C.own s i at h₂
  have hmin := ((C.own t).mem (i+1) hi).bounds.1
  have hmax := ((C.own s).mem (i+1) hi).bounds.2
  rw [C.ref_step t hi, e₁] at hmin
  rw [C.ref_step s hi, e₂] at hmax
  have hsum : C.gap i t p + C.gap i s q + (q-p) + C.body[i].size ≤ Nval := by
    rw [gap, gap, abs_of_pos (sub_pos.mpr h₁), abs_of_neg (sub_neg.mpr h₂), Row.size]
    simp only [Bool.not_true, Bool.not_false, Row.step_up, Row.step_down] at hmin hmax
    linarith
  linarith [C.gap_gt_kappa hi.le hp.label hu hp.path.bridge,
    C.gap_gt_kappa hi.le hq.label hu hq.path.bridge]

def Forced {ι : Type*} (U : ℝ) (i : ℕ) (hi : i < C.n)
    (T X : ι → ℝ) (a : ι) (bit : Bool) : Prop :=
  ¬ C.Can U i hi (T a) (X a) (!bit)

def NonIncreasing (bit : ℝ → Bool) : Prop :=
  ∀ ⦃p q : ℝ⦄, p ≤ q → bit q = true → bit p = true

structure CommonRule {ι : Type*} (U : ℝ) (i : ℕ) (hi : i < C.n)
    (T X : ι → ℝ) (bit : ℝ → Bool) : Prop where
  valid : ∀ a, C.Can U i hi (T a) (X a) (bit (X a))
  mono : NonIncreasing bit
  free : ∀ p, bit p = true ↔ (∃ a, p ≤ X a ∧ C.Forced U i hi T X a true) ∨
    (p < 0 ∧ ¬∃ a, X a ≤ p ∧ C.Forced U i hi T X a false)

variable {ι : Type*} {T X : ι → ℝ} {bit : ℝ → Bool}

theorem forced_up {hi : i < C.n} (h : C.CommonRule U i hi T X bit)
    (hp : 0 < p) (hb : bit p = true) : ∃ a, p ≤ X a ∧ C.Forced U i hi T X a true :=
  ((h.free p).mp hb).resolve_right fun h => hp.asymm h.1

theorem forced_down {hi : i < C.n} (h : C.CommonRule U i hi T X bit)
    (hp : p < 0) (hb : bit p = false) : ∃ a, X a ≤ p ∧ C.Forced U i hi T X a false := by
  by_contra he
  have := (h.free p).mpr (.inr ⟨hp, he⟩)
  simp [hb] at this

theorem common_rule_step (hi : i < C.n) (hu : ValidCap U)
    (h : ∀ a, C.Track U i (T a) (X a)) :
    ∃ bit, C.CommonRule U i hi T X bit := by
  classical
  let Up (p : ℝ) := ∃ a, p ≤ X a ∧ C.Forced U i hi T X a true
  let Down (p : ℝ) := ∃ a, X a ≤ p ∧ C.Forced U i hi T X a false
  let bit (p : ℝ) := decide (Up p ∨ (p < 0 ∧ ¬Down p))
  have e (p : ℝ) : bit p = true ↔ Up p ∨ (p < 0 ∧ ¬Down p) := decide_eq_true_iff
  refine ⟨bit, ?_, ?_, e⟩
  · intro a
    cases he : bit (X a)
    · by_contra hn
      have := (e (X a)).mpr (.inl ⟨a, le_rfl, hn⟩)
      simp [he] at this
    · rcases (e _).mp he with ⟨b, hab, hb⟩ | ⟨_, ha⟩
      · exact (C.compatible hi hu (h a) (h b) hab).resolve_right hb
      · exact Classical.byContradiction fun hn => ha ⟨a, le_rfl, hn⟩
  · intro p q hp hq
    apply (e p).mpr
    rcases (e q).mp hq with ⟨a, ha, h⟩ | ⟨hneg, hn⟩
    · exact .inl ⟨a, hp.trans ha, h⟩
    · refine .inr ⟨hp.trans_lt hneg, ?_⟩
      rintro ⟨a, ha, h⟩
      exact hn ⟨a, ha.trans hp, h⟩


structure CommonHistory {ι : Type*} (U : ℝ) (T : ι → ℝ) (Y : ℕ → ι → ℝ) : Prop where
  start : ∀ a, Y 0 a = C.w + T a
  tracks : ∀ i, i ≤ C.n → ∀ a, C.Track U i (T a) (Y i a)
  rules : ∀ i (hi : i < C.n), ∃ bit, C.CommonRule U i hi T (Y i) bit ∧
    ∀ a, Y (i+1) a = Y i a + C.body[i].step (bit (Y i a))

theorem build_common_history (T : ι → ℝ) (hu : ValidCap U) (ht : ∀ a, Label (T a)) :
    ∃ Y, C.CommonHistory U T Y := by
  suffices h : ∀ j ≤ C.n, ∃ Y : ℕ → ι → ℝ, (∀ a, Y 0 a = C.w + T a) ∧
      (∀ i, i ≤ j → ∀ a, C.Track U i (T a) (Y i a)) ∧
      ∀ i, i < j → ∀ hi : i < C.n, ∃ bit, C.CommonRule U i hi T (Y i) bit ∧
        ∀ a, Y (i+1) a = Y i a + C.body[i].step (bit (Y i a)) by
    obtain ⟨Y, h₀, h₁, h₂⟩ := h C.n le_rfl
    exact ⟨Y, h₀, h₁, fun i hi => h₂ i hi hi⟩
  intro j hj
  induction j with
  | zero =>
    refine ⟨fun _ a => C.w + T a, fun _ => rfl, ?_, by simp⟩
    intro i hi a
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨ht a, .nil (C.start_mem (ht a)), C.initial_control (ht a) hu⟩
  | succ j ih =>
    obtain ⟨Y, h₀, h₁, h₂⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨bit, hb⟩ := C.common_rule_step hj hu (h₁ j le_rfl)
    let next (a : ι) := Y j a + C.body[j].step (bit (Y j a))
    let Z (i : ℕ) := if i = j+1 then next else Y i
    have old (i : ℕ) (hi : i ≤ j) : Z i = Y i := by simp [Z, show i ≠ j+1 by omega]
    have new : Z (j+1) = next := by simp [Z]
    refine ⟨Z, by rw [old 0 (Nat.zero_le _)]; exact h₀, ?_, ?_⟩
    · intro i hi a
      rcases hi.eq_or_lt with rfl | hi
      · rw [new]
        exact C.move_track hj (h₁ j le_rfl a) (hb.valid a)
      · rw [old i (by omega)]
        exact h₁ i (by omega) a
    · intro i hi hi'
      rw [old i (by omega)]
      rcases (show i ≤ j by omega).eq_or_lt with rfl | hi
      · rw [new]
        exact ⟨bit, hb, fun _ => rfl⟩
      · rw [old (i+1) hi]
        exact h₂ i hi hi'

def Inward (p q : ℝ) (b : Bool) := if b then p ≤ q else q ≤ p

theorem inward_distance (a : Row) {b : Bool} (h : Inward p q b) :
    |(p + a.step b) - (q + a.step (!b))| = |(|p - q| - a.size)| := by
  cases b
  · change q ≤ p at h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp only [Row.size, Row.step_down, Bool.not_false, Row.step_up]
    congr 1
    ring
  · change p ≤ q at h
    rw [abs_of_nonpos (sub_nonpos.mpr h), ← abs_neg (-(p - q) - a.size)]
    simp only [Row.size, Row.step_up, Bool.not_true, Row.step_down]
    congr 1
    ring

theorem joint_step_bound {D : ℝ} {a : Row} (hd : a.size ≤ Nval)
    (hb : NonIncreasing bit) (hl : D < |p - q|) (hu : |p - q| < Nval - D) :
    |(p + a.step (bit p)) - (q + a.step (bit q))| < Nval - D := by
  by_cases e : bit p = bit q
  · rwa [e, add_sub_add_right_eq_sub]
  have hn : bit q = (!bit p) := by
    cases h₁ : bit p <;> cases h₂ : bit q <;> simp_all
  have hi : Inward p q (bit p) := by
    cases he : bit p
    · change q ≤ p
      by_contra! h
      have := hb h.le (by simpa [he] using hn)
      simp [he] at this
    · change p ≤ q
      by_contra! h
      exact e (he.trans (hb h.le he).symm)
  rw [hn, inward_distance a hi, abs_lt]
  constructor <;> linarith [a.size_nonneg]

theorem joint_upper {P Q : ℕ → ℝ} {L : ℝ}
    (hi : i ≤ C.n) (hd : |t - s| ≤ Hval) (hL : 0 ≤ L)
    (hP : P 0 = C.w + s) (hQ : Q 0 = C.w + t)
    (hl : ∀ j, j < i → rho (t - s) - L < |P j - Q j|)
    (hr : ∀ j, j < i → ∀ hj : j < C.n, ∃ bit, NonIncreasing bit ∧
      P (j+1) = P j + C.body[j].step (bit (P j)) ∧
      Q (j+1) = Q j + C.body[j].step (bit (Q j))) :
    |P i - Q i| < Nval - rho (t - s) + L := by
  rw [show Nval - rho (t - s) + L = Nval - (rho (t - s) - L) by ring]
  induction i with
  | zero =>
    rw [hP, hQ, add_sub_add_left_eq_sub, abs_sub_comm]
    linarith [rho_le_Q (t - s)]
  | succ i ih =>
    obtain ⟨bit, hb, hp, hq⟩ := hr i (Nat.lt_succ_self _) hi
    rw [hp, hq]
    exact joint_step_bound (C.size_bounds i hi).2 hb (hl i (Nat.lt_succ_self _))
      (ih (Nat.le_of_succ_le hi) (fun _ h => hl _ (by omega)) (fun _ h => hr _ (by omega)))

theorem joint_directed {Y : ℕ → ι → ℝ} (hu : ValidCap U)
    (h : C.CommonHistory U T Y) (hi : i ≤ C.n) (a d : ι)
    (hd : C.Budget U (T d) b) (hdir : 0 ≤ T d * (T d - T a)) :
    rho (T d - T a) - (b + 2) < |Y i a - Y i d| ∧
    |Y i a - Y i d| < Nval - rho (T d - T a) + (b + 2) := by
  have dist := (h.tracks _ hi d).label.dist (h.tracks _ hi a).label
  have low (j : ℕ) (hj : j ≤ C.n) :=
    C.lower_separation hj (h.tracks _ hj d).label hu
      (h.tracks _ hj d).path (h.tracks _ hj d).control hd
      (h.tracks _ hj a).path.bridge dist hdir
  refine ⟨low i hi, C.joint_upper (P := fun j => Y j a) (Q := fun j => Y j d) hi
    dist (by linarith [hd.1]) (h.start a) (h.start d) (fun j hj => low _ (hj.le.trans hi)) ?_⟩
  intro j _ hj
  obtain ⟨bit, hb, he⟩ := h.rules j hj
  exact ⟨bit, hb.mono, he a, he d⟩

theorem joint_separation {Y : ℕ → ι → ℝ} (hu : ValidCap U)
    (h : C.CommonHistory U T Y) (hi : i ≤ C.n) (a d : ι)
    (ha : C.Budget U (T a) b) (hd : C.Budget U (T d) b) :
    rho (T d - T a) - (b + 2) < |Y i a - Y i d| ∧
    |Y i a - Y i d| < Nval - rho (T d - T a) + (b + 2) := by
  rcases le_total |T a| |T d| with he | he
  · exact C.joint_directed hu h hi a d hd ((h.tracks _ hi d).label.direction he)
  · rw [rho_sub_comm, abs_sub_comm (Y i a) (Y i d)]
    exact C.joint_directed hu h hi d a ha ((h.tracks _ hi a).label.direction he)


theorem inward_choice (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i s p) (hq : C.Track U i t q) :
    (∃ bit, Inward p q bit ∧ C.Can U i hi s p bit) ∨
    (∃ bit, Inward q p bit ∧ C.Can U i hi t q bit) := by
  rcases le_total p q with h | h
  · rcases C.compatible hi hu hp hq h with h' | h'
    · exact .inl ⟨true, h, h'⟩
    · exact .inr ⟨false, h, h'⟩
  · rcases C.compatible hi hu hq hp h with h' | h'
    · exact .inr ⟨true, h, h'⟩
    · exact .inl ⟨false, h, h'⟩

theorem bridge_distance (a : Row) {b : Bool} (h : Inward q p b) :
    |(p + a.step (!b)) - (q + a.step b)| = |(|p - q| - a.size)| := by
  rw [abs_sub_comm, inward_distance a h, abs_sub_comm q p]

theorem inward_bridge (hi : i < C.n) (hu : ValidCap U) (hp : C.Prefix i s p)
    (hq : C.Track U i t q) (hb : C.Budget U t b) {c : Bool}
    (hin : Inward q p c) (hc : C.Can U i hi t q c)
    (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s)) :
    rho (t - s) - (b + 2) < |(|p - q| - C.body[i].size)| := by
  rw [← bridge_distance _ hin]
  exact C.lower_separation hi hq.label hu (C.prefix_step hi hq.path hc.1)
    hc.2 hb (C.bridge_step hi hp (!c)) hd hdir

theorem larger_inward_bridge (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i s p) (hq : C.Track U i t q) (hb : C.Budget U t b)
    {c : Bool} (hin : Inward q p c) (hc : C.Can U i hi t q c) (hle : |s| ≤ |t|) :
    rho (t - s) - (b + 2) < |(|p - q| - C.body[i].size)| :=
  C.inward_bridge hi hu hp.path hq hb hin hc (hq.label.dist hp.label) (hq.label.direction hle)

theorem opposite_bridge (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i s p) (hq : C.Track U i t q) (hb : C.Budget U t b)
    (hb' : C.Budget U s b) (hop : t * s ≤ 0) :
    rho (t - s) - (b + 2) < |(|p - q| - C.body[i].size)| := by
  rcases C.inward_choice hi hu hp hq with ⟨c, hin, hc⟩ | ⟨c, hin, hc⟩
  · rw [rho_sub_comm, abs_sub_comm p q]
    exact C.inward_bridge hi hu hq.path hp hb' hin hc (hp.label.dist hq.label)
      (opposite_direction (by rwa [mul_comm]))
  · exact C.inward_bridge hi hu hp.path hq hb hin hc (hq.label.dist hp.label)
      (opposite_direction hop)

theorem central_bridge (hi : i < C.n) (hp : C.Prefix i s p) {c : Bool}
    (hin : Inward q p c) (hq : C.Suffix (i+1) (q + C.body[i].step c) y)
    (hy : |t + y| < C.r) (hd : |t - s| ≤ Hval) :
    rho (t - s) - 4 < |(|p - q| - C.body[i].size)| := by
  rw [← bridge_distance _ hin]
  exact C.central_suffix hd (C.bridge_step hi hp (!c)) hq hy

theorem central_bridge_q (hi : i < C.n) (hp : C.Prefix i s p) {c : Bool}
    (hin : Inward q p c) (hq : C.Suffix (i+1) (q + C.body[i].step c) y)
    (hy : |t + y| < C.r) (hd : |t - s| = qval) :
    qval - 2 * C.r < |(|p - q| - C.body[i].size)| := by
  rw [← bridge_distance _ hin]
  exact C.central_suffix_q hd (C.bridge_step hi hp (!c)) hq hy


def signedOffset (t : ℝ) := sgn t * C.offset t

theorem signed_offset_lt (ht : Label t) : |C.signedOffset t| < 2 := by
  rcases ht.cases with h | h
  · simp [signedOffset, sgn, show 0 < t by linarith, C.offset_lt]
  · have ht' : t < 0 := by linarith
    simp [signedOffset, sgn, ht', ht'.not_gt, C.offset_lt]

theorem offset_dist (ht : Label t) :
    |t - C.offset t| = |t| - C.signedOffset t ∧ |t - C.offset t| ≤ Qval := by
  have hs := abs_lt.mp (C.offset_lt t)
  refine ⟨?_, by linarith [abs_sub t (C.offset t), C.offset_lt t, ht.2]⟩
  rcases ht.cases with h | h
  · have ht' : 0 < t := by linarith
    simp only [signedOffset, sgn, ite_eq_left ht', one_mul, abs_of_pos ht',
      abs_of_pos (show 0 < t - C.offset t by linarith)]
  · have ht' : t < 0 := by linarith
    simp only [signedOffset, sgn, ite_eq_right ht'.not_gt, ite_eq_left ht', neg_one_mul,
      abs_of_neg ht', abs_of_neg (show t - C.offset t < 0 by linarith)]
    ring

theorem offset_add_A (ht : Label t) : C.signedOffset t + C.A t < C.f := by
  have hp : Strip C.body (C.w + C.offset t) (C.own t C.n) := by
    simpa [Prefix, n] using C.own_prefix t (i := C.n) le_rfl
  have he := C.endpoint_alternative hp
  have hs := abs_lt.mp (C.offset_lt t)
  have ha : C.A t < 4 := by linarith [C.f_lt, (C.A_bounds t).2]
  have h₁ := C.r_lt
  have h₂ := C.f_lt
  rcases ht.cases with h | h
  · have ht' : 0 < t := by linarith
    simp only [signedOffset, sgn, own, A, ite_eq_left ht', one_mul] at he ha ⊢
    rw [abs_of_neg (by linarith)] at he
    rcases he with he | he <;> linarith
  · have ht' : t < 0 := by linarith
    simp only [signedOffset, sgn, own, A, ite_eq_right ht'.not_gt, ite_eq_left ht',
      neg_one_mul] at he ha ⊢
    rw [abs_of_pos (by linarith)] at he
    rcases he with he | he <;> linarith

theorem copy_inward (hi : i < C.n) (hp : C.Track U i t p)
    (h : ¬ Inward (C.own t i) p (C.refBit t i hi)) :
    Inward p (C.own t i) (C.refBit t i hi) ∧ C.Can U i hi t p (C.refBit t i hi) := by
  have hl := C.ref_legal t hi
  have hm := (C.own t).mem i hi.le
  have hc : C.Controlled U (i+1) t (p + C.body[i].step (C.refBit t i hi)) := by
    rw [Controlled, C.same_gap]
    exact hp.control
  cases e : C.refBit t i hi <;> rw [e] at h hl hc
  · change ¬p ≤ C.own t i at h
    exact ⟨(lt_of_not_ge h).le, (Row.legal_down hp.path.2).mpr
      (((Row.legal_down hm).mp hl).trans (lt_of_not_ge h).le), hc⟩
  · change ¬C.own t i ≤ p at h
    exact ⟨(lt_of_not_ge h).le, (Row.legal_up hp.path.2).mpr
      ((lt_of_not_ge h).le.trans ((Row.legal_up hm).mp hl)), hc⟩

theorem own_gap_bridge_signed (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hb : C.Budget U t b) :
    |t| - C.signedOffset t - (b + 2) < |C.gap i t p - C.body[i].size| := by
  by_cases h : Inward (C.own t i) p (C.refBit t i hi)
  · obtain ⟨h₁, h₂⟩ := C.own_gap hi hp.label
      (C.bridge_step hi hp.path (!(C.refBit t i hi)))
    rw [gap, C.ref_step t hi, bridge_distance _ h] at h₁
    rw [gap]
    linarith [(abs_lt.mp (C.signed_offset_lt hp.label)).1, hb.1]
  · obtain ⟨hin, hc⟩ := C.copy_inward hi hp h
    obtain ⟨he, hd⟩ := C.offset_dist hp.label
    have h₁ := C.inward_bridge hi hu (C.own_prefix t hi.le) hp hb hin hc
      (by linarith) (hp.label.direction (by linarith [hp.label.1, C.offset_lt t]))
    rw [rho_eq_abs hd, he, abs_sub_comm (C.own t i) p] at h₁
    exact h₁

theorem own_gap_bridge (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hb : C.Budget U t b) :
    |t| - (b + 2) - 2 < |C.gap i t p - C.body[i].size| := by
  linarith [C.own_gap_bridge_signed hi hu hp hb, (abs_lt.mp (C.signed_offset_lt hp.label)).2]

abbrev deviation (a : Row) := |a.size - Hval|

theorem strip_distance {p q : ℝ} (hp : InStrip p) (hq : InStrip q) : |p - q| ≤ Nval := by
  rw [abs_le]
  constructor <;> linarith [hp.bounds, hq.bounds]

theorem enlarged_control_aux {δ : ℝ} (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) {c : Bool} (hl : C.body[i].Legal p c)
    (hk : |t| - δ ≤ C.kappa U t)
    (hbridge : |t| - δ < |C.gap i t p - C.body[i].size|) :
    C.gap (i+1) t (p + C.body[i].step c) ≤
      Nval - |t| + 2 * deviation C.body[i] + δ := by
  have hk₀ : 0 ≤ deviation C.body[i] := abs_nonneg _
  by_cases hc : C.Controlled U (i+1) t (p + C.body[i].step c)
  · unfold Controlled at hc
    linarith
  have hv := lt_of_not_ge hc
  have he := (C.outward hi (C.gap_gt_kappa hi.le hp.label hu hp.path.bridge) hp.control c hv).2.2
  have hw : C.gap (i+1) t (p + C.body[i].step c) ≤ Nval :=
    strip_distance hl ((C.own t).mem _ hi)
  have hdev : |C.body[i].size - Hval| ≤ deviation C.body[i] := le_rfl
  rw [abs_le] at hdev
  rcases lt_abs.mp hbridge with h | h <;> linarith

theorem enlarged_control (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hb : C.Budget U t b) {c : Bool} (hl : C.body[i].Legal p c) :
    C.gap (i+1) t (p + C.body[i].step c) ≤
      Nval - |t| + 2 * deviation C.body[i] + (b + 2) + 2 := by
  have h := C.enlarged_control_aux (δ := b + 4) hi hu hp hl
    (by linarith [hb.2, (C.A_bounds t).1]) (by linarith [C.own_gap_bridge hi hu hp hb])
  linarith

theorem enlarged_control_signed (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hb : C.Budget U t b) {c : Bool} (hl : C.body[i].Legal p c) :
    C.gap (i+1) t (p + C.body[i].step c) ≤
      Nval - |t| + 2 * deviation C.body[i] + (C.signedOffset t + b + 2) :=
  C.enlarged_control_aux hi hu hp hl
    (by linarith [hb.2, (C.A_bounds t).1, (abs_lt.mp (C.signed_offset_lt hp.label)).1])
    (by linarith [C.own_gap_bridge_signed hi hu hp hb])

theorem enlarged_suffix {δ B : ℝ} (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) {c : Bool} (hl : C.body[i].Legal p c)
    (hk : |t| - δ ≤ C.kappa U t)
    (hg : C.gap (i+1) t (p + C.body[i].step c) ≤ Nval - |t| + δ)
    (hb : 2 ≤ B) (he : δ + C.A t ≤ B) :
    ∃ y, C.Suffix (i+1) (p + C.body[i].step c) y ∧ Accurate t y B := by
  have hpre := C.prefix_step hi hp.path hl
  obtain ⟨X, hx, hs⟩ := C.follow_until_end hi hp.label hu hk hpre (by linarith)
  exact ⟨_, hs, C.accurate_end hp.label (by simpa using hpre.append hs)
    (hx.bound _ hi le_rfl) hb (by linarith)⟩

theorem legal_step_suffix (hi : i < C.n) (hu : ValidCap U)
    (hp : C.Track U i t p) (hb : C.Budget U t b) {c : Bool} (hl : C.body[i].Legal p c) :
    ∃ y, C.Suffix (i+1) (p + C.body[i].step c) y ∧
      Accurate t y (2 * deviation C.body[i] + b + 8) := by
  have hk : 0 ≤ deviation C.body[i] := abs_nonneg _
  have ha := C.A_bounds t
  apply C.enlarged_suffix (δ := 2 * deviation C.body[i] + b + 4) hi hu hp hl
  · linarith [hb.2]
  · linarith [C.enlarged_control hi hu hp hb hl]
  · linarith [hb.1]
  · linarith [C.f_lt]

theorem inner_step_suffix (hi : i < C.n) (hp : C.Track C.U_main i t p)
    (ht : 10 ≤ |t| ∧ |t| ≤ Qval - 10) {c : Bool} (hl : C.body[i].Legal p c) :
    ∃ y, C.Suffix (i+1) (p + C.body[i].step c) y ∧
      Accurate t y (2 * deviation C.body[i] + 6) := by
  have hk : 0 ≤ deviation C.body[i] := abs_nonneg _
  have hb := C.inner_budget ht.2
  apply C.enlarged_suffix (δ := 2 * deviation C.body[i] + C.signedOffset t + 4)
    hi C.main_valid hp hl
  · linarith [hb.2, (C.A_bounds t).1, (abs_lt.mp (C.signed_offset_lt hp.label)).1]
  · linarith [C.enlarged_control_signed hi C.main_valid hp hb hl]
  · linarith
  · linarith [C.offset_add_A hp.label, C.f_lt]


theorem legal_step_test (hi : i < C.n) (hu : ValidCap U)
    (hq : C.Track U i t q) (hb : C.Budget U t b) {c : Bool} (hl : C.body[i].Legal q c)
    (hp : C.Bridged (i+1) s p) (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s)) :
    rho (t - s) - (2 * deviation C.body[i] + (b + 2) + 8) <
      |p - (q + C.body[i].step c)| := by
  obtain ⟨y, hy, ha⟩ := C.legal_step_suffix hi hu hq hb hl
  linarith [C.suffix_test hq.label hd hdir hp hy ha]

theorem inner_step_test (hi : i < C.n) (hq : C.Track C.U_main i t q)
    (ht : 10 ≤ |t| ∧ |t| ≤ Qval - 10) {c : Bool} (hl : C.body[i].Legal q c)
    (hp : C.Bridged (i+1) s p) (hd : |t - s| ≤ Hval) (hdir : 0 ≤ t * (t - s)) :
    rho (t - s) - (2 * deviation C.body[i] + 8) < |p - (q + C.body[i].step c)| := by
  obtain ⟨y, hy, ha⟩ := C.inner_step_suffix hi hq ht hl
  linarith [C.suffix_test hq.label hd hdir hp hy ha]

theorem projection_separation_main (hi : i < C.n)
    (hp : C.Track C.U_main i s p) (hq : C.Track C.U_main i t q)
    {a c : Bool} (ha : C.body[i].Legal p a) (hc : C.body[i].Legal q c) :
    rho (t - s) - (2 * deviation C.body[i] + 17) <
      |(p + C.body[i].step a) - (q + C.body[i].step c)| := by
  rcases le_total |s| |t| with h | h
  · have he := C.legal_step_test hi C.main_valid hq (C.main_budget hq.label) hc
      (C.bridge_step hi hp.path a) (hq.label.dist hp.label) (hq.label.direction h)
    linarith
  · rw [rho_sub_comm, abs_sub_comm]
    have he := C.legal_step_test hi C.main_valid hp (C.main_budget hp.label) ha
      (C.bridge_step hi hq.path c) (hp.label.dist hq.label) (hp.label.direction h)
    linarith

theorem projection_separation_inner (hi : i < C.n)
    (hp : C.Track C.U_main i s p) (hq : C.Track C.U_main i t q)
    (hs : 10 ≤ |s| ∧ |s| ≤ Qval - 10) (ht : 10 ≤ |t| ∧ |t| ≤ Qval - 10)
    {a c : Bool} (ha : C.body[i].Legal p a) (hc : C.body[i].Legal q c) :
    rho (t - s) - (2 * deviation C.body[i] + 8) <
      |(p + C.body[i].step a) - (q + C.body[i].step c)| := by
  rcases le_total |s| |t| with h | h
  · exact C.inner_step_test hi hq ht hc (C.bridge_step hi hp.path a)
      (hq.label.dist hp.label) (hq.label.direction h)
  · rw [rho_sub_comm, abs_sub_comm]
    exact C.inner_step_test hi hp hs ha (C.bridge_step hi hq.path c)
      (hp.label.dist hq.label) (hp.label.direction h)

end TwoRefContext
end C95
