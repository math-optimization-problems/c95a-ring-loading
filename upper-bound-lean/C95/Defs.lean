module


public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-
Derived from Jing Qian, C95 (2026), revision 0e56915.
MIT license, reproduced in LICENSE.
Numerical calibration (Q = 45, 56/45 bound) and downstream adaptations belong to this development.
-/

@[expose] public section
noncomputable section

namespace C95

def RingLoadingGoal : Prop :=
  ∀ (m : ℕ) (u v : Fin m → ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 56 / 45

abbrev Nval : ℝ := 180
abbrev Hval : ℝ := 90
abbrev Qval : ℝ := 45
abbrev hval : ℝ := 44
abbrev Tval : ℝ := 42
def hFormal (d : ℝ) : ℝ := max 25 (min 27 (7+|d-Hval|))

theorem hFormal_min (d : ℝ) : 25 ≤ hFormal d := le_max_left _ _

theorem hFormal_max (d : ℝ) : hFormal d ≤ 27 :=
  max_le (by norm_num) (min_le_left _ _)

theorem hFormal_step {d : ℝ} (h : |d-Hval| ≤ 20) : 7+|d-Hval| ≤ hFormal d :=
  le_max_of_le_right (le_min (by linarith) le_rfl)

theorem hFormal_pos {d : ℝ} (l : Hval ≤ d) (h : d-Hval ≤ 18) : hFormal d ≤ 25 := by
  unfold hFormal
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith))

theorem hFormal_tiny {d : ℝ} (l : Hval ≤ d) (h : d-Hval ≤ 14) : hFormal d ≤ 25 := by
  unfold hFormal
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

abbrev hStar : ℝ := 49 / 2
abbrev qval : ℝ := 41


def rho (x : ℝ) : ℝ := |x - (round (x / Hval) : ℝ) * Hval|

theorem rho_nonneg (x : ℝ) : 0 ≤ rho x := abs_nonneg _

private theorem rho_scale (x : ℝ) (k : ℤ) :
    |x - (k : ℝ) * Hval| = |x / Hval - k| * Hval := by
  unfold Hval
  rw [show x - k * (90 : ℝ) = (x / 90 - k) * 90 by ring, abs_mul]
  norm_num

theorem rho_le_dist (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ) * Hval| := by
  rw [rho, rho_scale, rho_scale]
  exact mul_le_mul_of_nonneg_right (round_le _ _) (by norm_num [Hval])

theorem rho_le_abs (x : ℝ) : rho x ≤ |x| := by simpa using rho_le_dist x 0

theorem rho_le_Q (x : ℝ) : rho x ≤ Qval := by
  rw [rho, rho_scale]
  linarith [abs_sub_round (x / Hval)]

@[simp] theorem rho_neg (x : ℝ) : rho (-x) = rho x := by
  have aux (t : ℝ) : rho (-t) ≤ rho t := by
    apply le_trans (rho_le_dist _ (-round (t / Hval)))
    rw [Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    exact le_rfl
  exact le_antisymm (aux x) (by simpa only [neg_neg] using aux (-x))

theorem rho_sub_comm (x y : ℝ) : rho (x - y) = rho (y - x) := by
  rw [← rho_neg, neg_sub]

@[simp] theorem rho_periodic (x : ℝ) (k : ℤ) : rho (x + (k : ℝ) * Hval) = rho x := by
  unfold rho
  rw [add_div, mul_div_cancel_right₀ _ (by norm_num [Hval] : Hval ≠ 0),
    round_add_intCast, Int.cast_add]
  congr 1
  ring

theorem rho_eq_zero_iff {x : ℝ} : rho x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) * Hval := by
  constructor
  · intro h
    exact ⟨round (x / Hval), sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨k, rfl⟩
    exact le_antisymm (by simpa using rho_le_dist ((k : ℝ) * Hval) k) (rho_nonneg _)

theorem rho_add_le (x y : ℝ) : rho (x + y) ≤ rho x + rho y := by
  apply le_trans (rho_le_dist _ (round (x / Hval) + round (y / Hval)))
  rw [Int.cast_add, add_mul, add_sub_add_comm]
  exact abs_add_le _ _

theorem rho_lipschitz (x y : ℝ) : |rho x - rho y| ≤ |x - y| := by
  have aux (a b : ℝ) : rho a ≤ |a - b| + rho b :=
    (rho_le_dist _ (round (b / Hval))).trans (abs_sub_le _ b _)
  have h := aux y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [aux x y]⟩

theorem rho_eq_min {x : ℝ} (hx : |x| ≤ Hval) : rho x = min |x| (Hval - |x|) := by
  have eq : rho x = rho |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, rho_neg]
  rw [eq]
  have lo := abs_nonneg x
  by_cases h : |x| < Qval
  · have hr : round (|x| / Hval) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [rho, hr, Int.cast_zero, zero_mul, sub_zero, abs_abs, min_eq_left (by linarith)]
  · have hr : round (|x| / Hval) = 1 := by
      apply round_eq_iff.mpr
      norm_num [Set.mem_Ico, Hval]
      constructor <;> linarith
    rw [rho, hr, Int.cast_one, one_mul, abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

theorem rho_eq_abs {x : ℝ} (h : |x| ≤ Qval) : rho x = |x| := by
  rw [rho_eq_min (by linarith : |x| ≤ Hval), min_eq_left (by linarith)]


structure Row where
  u : ℝ
  v : ℝ
  hu : 0 ≤ u
  hv : 0 ≤ v

namespace Row
variable (a : Row)

def size : ℝ := a.u + a.v
def mid : ℝ := (a.u - a.v) / 2
def step (b : Bool) : ℝ := if b then a.v else -a.u
def swap : Row := ⟨a.v, a.u, a.hv, a.hu⟩
def scale (c : ℝ) (hc : 0 ≤ c) : Row :=
  ⟨c * a.u, c * a.v, mul_nonneg hc a.hu, mul_nonneg hc a.hv⟩

@[simp] theorem step_up : a.step true = a.v := rfl
@[simp] theorem step_down : a.step false = -a.u := rfl
@[simp] theorem swap_swap : a.swap.swap = a := rfl
@[simp] theorem swap_size : a.swap.size = a.size := add_comm _ _
@[simp] theorem swap_mid : a.swap.mid = -a.mid := by simp [mid, swap]; ring
@[simp] theorem swap_step (b : Bool) : a.swap.step (!b) = -a.step b := by
  cases b <;> simp [swap]
@[simp] theorem scale_size (c : ℝ) (hc : 0 ≤ c) : (a.scale c hc).size = c * a.size :=
  (mul_add _ _ _).symm
@[simp] theorem scale_step (c : ℝ) (hc : 0 ≤ c) (b : Bool) :
    (a.scale c hc).step b = c * a.step b := by cases b <;> simp [scale]

theorem size_nonneg : 0 ≤ a.size := add_nonneg a.hu a.hv
theorem abs_mid : |a.mid| ≤ a.size / 2 := by
  rw [mid, size, abs_le]
  constructor <;> linarith [a.hu, a.hv]

end Row

def InStrip (x : ℝ) : Prop := |x| ≤ Hval
theorem InStrip.bounds {x : ℝ} (h : InStrip x) : -Hval ≤ x ∧ x ≤ Hval := abs_le.mp h
theorem InStrip.neg {x : ℝ} (h : InStrip x) : InStrip (-x) := by
  simpa only [InStrip, abs_neg] using h

def Row.Legal (a : Row) (p : ℝ) (b : Bool) : Prop := InStrip (p + a.step b)

theorem Row.legal_up {a : Row} {p : ℝ} (hp : InStrip p) :
    a.Legal p true ↔ p ≤ Hval - a.v := by
  rw [Legal, InStrip, step_up, abs_le]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith [hp.bounds.1, a.hv]

theorem Row.legal_down {a : Row} {p : ℝ} (hp : InStrip p) :
    a.Legal p false ↔ a.u - Hval ≤ p := by
  rw [Legal, InStrip, step_down, abs_le]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; constructor <;> linarith [hp.bounds.2, a.hu]

theorem Row.overlap {a : Row} {p : ℝ} (hp : InStrip p) :
    a.Legal p false ∧ a.Legal p true ↔ |p - a.mid| ≤ (Nval - a.size) / 2 := by
  rw [Row.legal_up hp, Row.legal_down hp, abs_le, mid, size]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Row.backward_overlap {a : Row} {p : ℝ} (hp : InStrip p) :
    InStrip (p - a.step false) ∧ InStrip (p - a.step true) ↔
      |p + a.mid| ≤ (Nval - a.size) / 2 := by
  simp only [InStrip, step_down, step_up, abs_le, mid, size]
  have := hp.bounds
  constructor
  · rintro ⟨⟨_, h⟩, h', _⟩; constructor <;> linarith
  · rintro ⟨h, h'⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a.hu, a.hv]

theorem Row.greedy {a : Row} {p : ℝ} (hd : a.size ≤ Nval) (hp : InStrip p) :
    (p ≤ a.mid → a.Legal p true) ∧ (a.mid ≤ p → a.Legal p false) := by
  rw [Row.legal_up hp, Row.legal_down hp, Row.mid]
  unfold Row.size at hd
  constructor <;> intro h <;> linarith

theorem Row.backward_greedy {a : Row} {p : ℝ} (hd : a.size ≤ Nval) (hp : InStrip p) :
    (p ≤ -a.mid → InStrip (p - a.step false)) ∧
    (-a.mid ≤ p → InStrip (p - a.step true)) := by
  rw [Row.mid, Row.step_down, Row.step_up, InStrip, InStrip, abs_le, abs_le]
  unfold Row.size at hd
  constructor <;> intro h <;> constructor <;> linarith [hp.bounds, a.hu, a.hv]

def steps (rs : List Row) (bits : List Bool) := List.zipWith Row.step rs bits

def discrepancy (z : List ℝ) (k : ℕ) : ℝ := |2 * (z.take k).sum - z.sum|

def wordCost (rs : List Row) (bits : List Bool) : ℝ :=
  (Finset.range (rs.length + 1)).sup' (by simp) (discrepancy (steps rs bits))

theorem wordCost_le_iff {rs : List Row} {bs : List Bool} {B : ℝ} :
    wordCost rs bs ≤ B ↔ ∀ k ≤ rs.length, discrepancy (steps rs bs) k ≤ B := by
  simp [wordCost, Finset.sup'_le_iff, Nat.lt_succ_iff]

def NoCheap (rs : List Row) (B : ℝ) : Prop :=
  ∀ bs : List Bool, bs.length = rs.length →
    ∃ k ≤ rs.length, B < discrepancy (steps rs bs) k

theorem noCheap_iff_cost {rs : List Row} {B : ℝ} :
    NoCheap rs B ↔ ∀ bs : List Bool, bs.length = rs.length → B < wordCost rs bs := by
  simp only [NoCheap, ← not_le, wordCost_le_iff, not_forall, exists_prop]

def StripWord (rs : List Row) (bits : List Bool) (x : ℝ) :=
  bits.length = rs.length ∧
    ∀ k ≤ rs.length, InStrip (x + ((steps rs bits).take k).sum)

def OpenRun (D : ℝ → Prop) : List Row → ℝ → ℝ → Prop
  | [], x, y => x = y
  | a :: rs, x, y => D x ∧ ∃ b, OpenRun D rs (x + a.step b) y

def Run (D : ℝ → Prop) (rs : List Row) (x y : ℝ) : Prop :=
  OpenRun D rs x y ∧ D y

abbrev Strip := Run InStrip
def Bridge (rs : List Row) (x y : ℝ) := InStrip x ∧ OpenRun InStrip rs x y

section Runs
variable {D : ℝ → Prop} {rs as bs : List Row} {x y z : ℝ} {a : Row}

theorem Run.start (h : Run D rs x y) : D x := by
  cases rs with
  | nil => exact (show x = y from h.1).symm ▸ h.2
  | cons a rs => exact h.1.1

theorem Run.bridge (h : Strip rs x y) : Bridge rs x y := ⟨h.start, h.1⟩

theorem Run.nil (h : D x) : Run D [] x x := ⟨rfl, h⟩
theorem run_nil : Run D [] x y ↔ x = y ∧ D y := Iff.rfl

theorem run_cons : Run D (a :: rs) x y ↔ D x ∧ ∃ b, Run D rs (x + a.step b) y := by
  simp only [Run, OpenRun, and_assoc, exists_and_right]

theorem Run.cons (hx : D x) (b : Bool) (h : Run D rs (x + a.step b) y) :
    Run D (a :: rs) x y := run_cons.mpr ⟨hx, b, h⟩

theorem openRun_append :
    OpenRun D (as ++ bs) x z ↔ ∃ y, OpenRun D as x y ∧ OpenRun D bs y z := by
  induction as generalizing x with
  | nil => simp [OpenRun]
  | cons a as ih =>
    simp only [List.cons_append, OpenRun, ih]
    constructor
    · rintro ⟨hx, b, y, ha, hb⟩; exact ⟨y, ⟨hx, b, ha⟩, hb⟩
    · rintro ⟨y, ⟨hx, b, ha⟩, hb⟩; exact ⟨hx, b, y, ha, hb⟩

theorem run_append : Run D (as ++ bs) x z ↔ ∃ y, Run D as x y ∧ Run D bs y z := by
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨p, h₁, h₂⟩ := openRun_append.mp h
    have ht : Run D bs p z := ⟨h₂, hz⟩
    exact ⟨p, ⟨h₁, ht.start⟩, ht⟩
  · rintro ⟨p, h₁, h₂⟩
    exact ⟨openRun_append.mpr ⟨p, h₁.1, h₂.1⟩, h₂.2⟩

theorem Run.append (h : Run D as x y) (g : Run D bs y z) : Run D (as ++ bs) x z :=
  run_append.mpr ⟨y, h, g⟩

theorem Run.snoc (h : Run D rs x y) (b : Bool) (hy : D (y + a.step b)) :
    Run D (rs ++ [a]) x (y + a.step b) := h.append (.cons h.2 b (.nil hy))

theorem Run.reach (h : Strip rs x y) (a : Row) (b : Bool) :
    Bridge (rs ++ [a]) x (y + a.step b) :=
  ⟨h.start, openRun_append.mpr ⟨y, h.1, h.2, b, rfl⟩⟩

theorem Run.swapNeg (h : Run D rs x y) (hd : ∀ p, D p → D (-p)) :
    Run D (rs.map Row.swap) (-x) (-y) := by
  induction rs generalizing x with
  | nil => obtain ⟨rfl, h⟩ := run_nil.mp h; exact .nil (hd _ h)
  | cons a rs ih =>
    obtain ⟨hx, b, ht⟩ := run_cons.mp h
    apply Run.cons (hd _ hx) (!b)
    rw [Row.swap_step, ← neg_add]
    exact ih ht

theorem Run.revNeg (h : Run D rs x y) (hd : ∀ p, D p → D (-p)) :
    Run D rs.reverse (-y) (-x) := by
  induction rs generalizing x with
  | nil => obtain ⟨rfl, h⟩ := run_nil.mp h; exact .nil (hd _ h)
  | cons a rs ih =>
    obtain ⟨hx, b, ht⟩ := run_cons.mp h
    rw [List.reverse_cons]
    have he : -(x + a.step b) + a.step b = -x := by ring
    exact he ▸ (ih ht).snoc (a := a) b (he.symm ▸ hd _ hx)

end Runs

theorem run_iff_word {D : ℝ → Prop} {rs : List Row} {x y : ℝ} :
    Run D rs x y ↔ ∃ bs : List Bool, bs.length = rs.length ∧
      x + (steps rs bs).sum = y ∧ ∀ k ≤ rs.length, D (x + ((steps rs bs).take k).sum) := by
  induction rs generalizing x with
  | nil => simp [run_nil, steps]; grind
  | cons a rs ih =>
    rw [run_cons]
    constructor
    · rintro ⟨hx, b, h⟩
      obtain ⟨bs, hl, he, hh⟩ := ih.mp h
      refine ⟨b :: bs, by simp [hl], ?_, ?_⟩
      · simpa [steps, add_assoc] using he
      · rintro (_ | k) hk
        · simpa using hx
        · simpa [steps, add_assoc] using hh k (Nat.le_of_succ_le_succ hk)
    · rintro ⟨_ | ⟨b, bs⟩, hl, he, hh⟩
      · simp at hl
      refine ⟨by simpa using hh 0 (Nat.zero_le _), b, ih.mpr ⟨bs, by simpa using hl, ?_, ?_⟩⟩
      · simpa [steps, add_assoc] using he
      · intro k hk
        simpa [steps, add_assoc] using hh (k+1) (Nat.succ_le_succ hk)

theorem strip_iff_word {rs : List Row} {x y : ℝ} :
    Strip rs x y ↔ ∃ bits, StripWord rs bits x ∧ x + (steps rs bits).sum = y := by
  rw [Strip, run_iff_word]
  simp only [StripWord, and_left_comm, and_comm]

def Center (B p : ℝ) := |2 * p| ≤ B

theorem Center.neg {B p : ℝ} (h : Center B p) : Center B (-p) := by
  simpa only [Center, mul_neg, abs_neg] using h

theorem centered_iff {rs : List Row} {B : ℝ} :
    (∃ x, Run (Center B) rs x (-x)) ↔
      ∃ bs : List Bool, bs.length = rs.length ∧ wordCost rs bs ≤ B := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨bs, hl, he, hh⟩ := run_iff_word.mp h
    refine ⟨bs, hl, wordCost_le_iff.mpr ?_⟩
    intro k hk
    unfold discrepancy
    rw [show 2 * ((steps rs bs).take k).sum - (steps rs bs).sum =
      2 * (x + ((steps rs bs).take k).sum) by linarith]
    exact hh k hk
  · rintro ⟨bs, hl, h⟩
    refine ⟨-(steps rs bs).sum / 2, run_iff_word.mpr ⟨bs, hl, by ring, ?_⟩⟩
    intro k hk
    unfold Center
    rw [show 2 * (-(steps rs bs).sum / 2 + ((steps rs bs).take k).sum) =
      2 * ((steps rs bs).take k).sum - (steps rs bs).sum by ring]
    exact wordCost_le_iff.mp h k hk

theorem noCheap_iff {rs : List Row} {B : ℝ} :
    NoCheap rs B ↔ ¬ ∃ x, Run (Center B) rs x (-x) := by
  rw [centered_iff, noCheap_iff_cost]
  simp


theorem steps_length {rows : List Row} {bits : List Bool} (h : bits.length = rows.length) :
    (steps rows bits).length = rows.length := by simp [steps, h]

theorem steps_swap (rows : List Row) (bits : List Bool) :
    steps (rows.map Row.swap) (bits.map Bool.not) = (steps rows bits).map Neg.neg := by
  induction rows generalizing bits with
  | nil => simp [steps]
  | cons a rows ih =>
    cases bits with
    | nil => simp [steps]
    | cons b bs =>
      change a.swap.step (!b) :: _ = (-a.step b) :: _
      rw [Row.swap_step]
      exact congrArg (_ :: ·) (ih bs)

theorem skew_discrepancies (u v : List ℝ) :
    (∀ k ≤ v.length, discrepancy (v ++ u.map Neg.neg) k = discrepancy (u ++ v) (u.length + k)) ∧
    (∀ k ≤ u.length, discrepancy (v ++ u.map Neg.neg) (v.length + k) = discrepancy (u ++ v) k) := by
  have negSum (w : List ℝ) : (w.map Neg.neg).sum = -w.sum := by
    induction w with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  constructor
  · intro k hk
    rw [discrepancy, discrepancy, List.take_append_of_le_length hk,
      List.take_length_add_append, List.sum_append, negSum, List.sum_append, List.sum_append]
    congr 1
    ring
  · intro k hk
    rw [discrepancy, discrepancy, List.take_length_add_append,
      List.take_append_of_le_length hk, ← List.map_take, List.sum_append, List.sum_append,
      List.sum_append, negSum, negSum, ← abs_neg (2 * (u.take k).sum - (u.sum + v.sum))]
    congr 1
    ring

theorem skew_rotation_cost {a b : List Row} {w z : List Bool}
    (hw : w.length = a.length) (hz : z.length = b.length) :
    wordCost (b ++ a.map Row.swap) (z ++ w.map Bool.not) = wordCost (a ++ b) (w ++ z) := by
  have he : steps (b ++ a.map Row.swap) (z ++ w.map Bool.not) =
      steps b z ++ (steps a w).map Neg.neg := by
    rw [← steps_swap]
    exact List.zipWith_append hz.symm
  have he' : steps (a ++ b) (w ++ z) = steps a w ++ steps b z := List.zipWith_append hw.symm
  obtain ⟨h₁, h₂⟩ := skew_discrepancies (steps a w) (steps b z)
  rw [steps_length hw, steps_length hz] at h₁ h₂
  have left := wordCost_le_iff.mp (le_refl (wordCost (b ++ a.map Row.swap) (z ++ w.map Bool.not)))
  have right := wordCost_le_iff.mp (le_refl (wordCost (a ++ b) (w ++ z)))
  rw [he, List.length_append, List.length_map] at left
  rw [he', List.length_append] at right
  apply le_antisymm
  · rw [wordCost_le_iff, he, List.length_append, List.length_map]
    intro k hk
    rcases le_total k b.length with h | h
    · rw [h₁ k h]; exact right _ (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [h₂ j (by omega)]; exact right _ (by omega)
  · rw [wordCost_le_iff, he', List.length_append]
    intro k hk
    rcases le_total k a.length with h | h
    · rw [← h₂ k h]; exact left _ (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← h₁ j (by omega)]; exact left _ (by omega)

theorem reverse_discrepancy (z : List ℝ) (k : ℕ) :
    discrepancy z.reverse k = discrepancy z (z.length - k) := by
  rw [discrepancy, discrepancy, List.take_reverse, List.sum_reverse, List.sum_reverse,
    ← abs_neg (2 * (z.take (z.length - k)).sum - z.sum)]
  congr 1
  linarith [List.sum_take_add_sum_drop z (z.length - k)]

theorem reverse_cost {rs : List Row} {w : List Bool} (hw : w.length = rs.length) :
    wordCost rs.reverse w.reverse = wordCost rs w := by
  have he : steps rs.reverse w.reverse = (steps rs w).reverse :=
    (List.reverse_zipWith hw.symm).symm
  apply le_antisymm
  · rw [wordCost_le_iff, he]
    intro k _
    rw [reverse_discrepancy, steps_length hw]
    exact wordCost_le_iff.mp le_rfl _ (Nat.sub_le _ _)
  · rw [wordCost_le_iff]
    intro k hk
    have h := wordCost_le_iff.mp (le_refl (wordCost rs.reverse w.reverse)) (rs.length - k)
      (by rw [List.length_reverse]; omega)
    rw [he, reverse_discrepancy, steps_length hw, Nat.sub_sub_self hk] at h
    exact h

theorem scale_cost (rs : List Row) (w : List Bool) {c : ℝ} (hc : 0 < c) :
    wordCost (rs.map fun a => a.scale c hc.le) w = c * wordCost rs w := by
  have he : steps (rs.map fun a => a.scale c hc.le) w = (steps rs w).map (c * ·) := by
    induction rs generalizing w with
    | nil => simp [steps]
    | cons a rs ih =>
      cases w with
      | nil => simp [steps]
      | cons b w =>
        change (a.scale c hc.le).step b :: _ = (c * a.step b) :: _
        rw [Row.scale_step]
        exact congrArg (_ :: ·) (ih w)
  have scaleSum (z : List ℝ) : (z.map (c * ·)).sum = c * z.sum := by
    induction z with
    | nil => simp
    | cons _ _ ih => simp [ih, mul_add]
  have hd (k : ℕ) : discrepancy (steps (rs.map fun a => a.scale c hc.le) w) k =
      c * discrepancy (steps rs w) k := by
    rw [he, discrepancy, discrepancy, ← List.map_take, scaleSum, scaleSum,
      show ∀ x y : ℝ, 2 * (c * x) - c * y = c * (2 * x - y) by intros; ring,
      abs_mul, abs_of_pos hc]
  apply le_antisymm
  · rw [wordCost_le_iff, List.length_map]
    intro k hk
    rw [hd]
    exact mul_le_mul_of_nonneg_left (wordCost_le_iff.mp le_rfl k hk) hc.le
  · rw [mul_comm, ← le_div_iff₀ hc, wordCost_le_iff]
    intro k hk
    rw [le_div_iff₀ hc, mul_comm, ← hd]
    exact wordCost_le_iff.mp le_rfl k (by simpa using hk)

theorem skew_rotation_preserves_no_cheap_word {a b : List Row} {B : ℝ}
    (h : NoCheap (a ++ b) B) : NoCheap (b ++ a.map Row.swap) B := by
  rw [noCheap_iff] at *
  rintro ⟨x, hx⟩
  obtain ⟨y, hb, ha⟩ := run_append.mp hx
  have h' := ha.swapNeg (fun _ => Center.neg)
  simp [List.map_map, Function.comp_def] at h'
  exact h ⟨-y, by rw [neg_neg]; exact h'.append hb⟩

theorem reverse_preserves_no_cheap_word {rs : List Row} {B : ℝ}
    (h : NoCheap rs B) : NoCheap rs.reverse B := by
  rw [noCheap_iff] at *
  rintro ⟨x, hx⟩
  exact h ⟨x, by simpa using hx.revNeg (fun _ => Center.neg)⟩

inductive Reorder (rs : List Row) : List Row → Prop
  | refl : Reorder rs rs
  | skew {a b} : Reorder rs (a ++ b) → Reorder rs (b ++ a.map Row.swap)
  | rev {a} : Reorder rs a → Reorder rs a.reverse

theorem Reorder.noCheap {rs ss : List Row} {B : ℝ} (h : Reorder rs ss)
    (hn : NoCheap rs B) : NoCheap ss B := by
  induction h with
  | refl => exact hn
  | skew _ ih => exact skew_rotation_preserves_no_cheap_word ih
  | rev _ ih => exact reverse_preserves_no_cheap_word ih

structure Normalized (rs : List Row) : Prop where
  nonempty : 1 ≤ rs.length
  sizes : ∀ a ∈ rs, 0 < a.size ∧ a.size ≤ Nval
  largest : ∃ a ∈ rs, a.size = Nval
  split_pos : ∀ a ∈ rs, 0 < a.u ∧ 0 < a.v
  no_cheap_word : NoCheap rs (Nval + hval)

theorem Reorder.normalized {rs ss : List Row} (h : Reorder rs ss) (hn : Normalized rs) :
    Normalized ss := by
  have perm : ∀ d, (∃ a ∈ ss, a.size = d) ↔ ∃ a ∈ rs, a.size = d := by
    intro d
    induction h with
    | refl => rfl
    | rev _ ih => simpa using ih
    | skew _ ih =>
      rw [← ih]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro ⟨a, ha | ⟨b, hb, rfl⟩, e⟩
        · exact ⟨a, .inr ha, e⟩
        · exact ⟨b, .inl hb, by simpa using e⟩
      · rintro ⟨a, ha | ha, e⟩
        · exact ⟨a.swap, .inr ⟨a, ha, rfl⟩, by simpa using e⟩
        · exact ⟨a, .inl ha, e⟩
  have hm := (perm _).mpr hn.largest
  refine ⟨?_, ?_, hm, ?_, h.noCheap hn.no_cheap_word⟩
  · obtain ⟨a, ha, _⟩ := hm
    exact List.length_pos_of_mem ha
  · intro a ha
    obtain ⟨b, hb, he⟩ := (perm a.size).mp ⟨a, ha, rfl⟩
    rw [← he]
    exact hn.sizes _ hb
  · have hpos := hn.split_pos
    clear hm perm
    induction h with
    | refl => exact hpos
    | rev _ ih => simpa using ih
    | skew _ ih =>
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact ih _ (List.mem_append_right _ ha)
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (ih b (List.mem_append_left _ hb)).symm


private theorem insert_zeros {rs : List Row} {D : ℝ → Prop} {x y : ℝ}
    (h : Run D (rs.filter fun a => decide (0 < a.size)) x y) : Run D rs x y := by
  induction rs generalizing x with
  | nil => exact h
  | cons a rs ih =>
    by_cases hp : 0 < a.size
    · simp only [List.filter_cons, decide_eq_true hp, ite_true, run_cons] at h
      obtain ⟨hx, b, hb⟩ := h
      exact .cons hx b (ih hb)
    · simp only [List.filter_cons, decide_eq_false hp, Bool.false_eq_true, ite_false] at h
      have hv : a.v = 0 := by unfold Row.size at hp; linarith [a.hu, a.hv]
      apply Run.cons h.start true
      simpa [hv] using ih h

private theorem unscale {rs : List Row} {c B x y : ℝ} (hc : 0 < c)
    (h : Run (Center B) (rs.map fun a => a.scale c hc.le) x y) :
    Run (Center (B / c)) rs (x / c) (y / c) := by
  have bound {p : ℝ} (hp : Center B p) : Center (B / c) (p / c) := by
    rw [Center, ← mul_div_assoc, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right hp hc.le
  induction rs generalizing x with
  | nil => obtain ⟨rfl, h⟩ := run_nil.mp h; exact .nil (bound h)
  | cons a rs ih =>
    obtain ⟨hx, b, ht⟩ := run_cons.mp h
    apply Run.cons (bound hx) b
    simpa [add_div, mul_div_cancel_left₀ _ hc.ne'] using ih ht

private theorem run_mono {rs : List Row} {A B x y : ℝ} (hab : A ≤ B)
    (h : Run (Center A) rs x y) : Run (Center B) rs x y := by
  obtain ⟨bs, hl, he, hh⟩ := run_iff_word.mp h
  exact run_iff_word.mpr ⟨bs, hl, he, fun k hk => le_trans (hh k hk) hab⟩

private theorem normalized_or_cheap_pos (rs : List Row) (hs : ∀ a ∈ rs, a.size ≤ 1)
    (ht : ∀ a ∈ rs, 0 < a.u ∧ 0 < a.v) :
    (∃ ss, Normalized ss) ∨ ∃ x, Run (Center (56 / 45)) rs x (-x) := by
  classical
  by_cases hp : ∃ a ∈ rs, 0 < a.size
  · obtain ⟨a, ha, hp⟩ := hp
    obtain ⟨b, hb, hm⟩ := Finset.exists_max_image rs.toFinset Row.size
      ⟨a, List.mem_toFinset.mpr ha⟩
    simp only [List.mem_toFinset] at hb hm
    have hb' := hp.trans_le (hm _ ha)
    let c := Nval / b.size
    have hc : 0 < c := div_pos (by norm_num [Nval]) hb'
    have he : c * b.size = Nval := div_mul_cancel₀ _ hb'.ne'
    let ss := (rs.map fun t => t.scale c hc.le).filter fun t => decide (0 < t.size)
    by_cases hn : NoCheap ss (Nval + hval)
    · left
      have hmem : b.scale c hc.le ∈ ss := by
        simp only [ss, List.mem_filter, List.mem_map, decide_eq_true_eq, Row.scale_size, he]
        exact ⟨⟨b, hb, rfl⟩, by norm_num [Nval]⟩
      refine ⟨ss, List.length_pos_of_mem hmem, ?_, ⟨_, hmem, by simpa using he⟩, ?_, hn⟩
      swap
      · intro t h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
        exact ⟨mul_pos hc (ht a ha).1,mul_pos hc (ht a ha).2⟩
      intro t ht
      simp only [ss, List.mem_filter, List.mem_map, decide_eq_true_eq] at ht
      obtain ⟨⟨t, ht, rfl⟩, hpos⟩ := ht
      exact ⟨hpos, by rw [Row.scale_size, ← he]; exact mul_le_mul_of_nonneg_left (hm _ ht) hc.le⟩
    · right
      rw [noCheap_iff, not_not] at hn
      obtain ⟨x, hx⟩ := hn
      have h := unscale hc (insert_zeros hx)
      rw [neg_div] at h
      have hle : Nval ≤ c := by nlinarith [hs b hb]
      exact ⟨_, run_mono ((div_le_iff₀ hc).mpr (by linarith)) h⟩
  · right
    have he : (rs.filter fun a => decide (0 < a.size)) = [] := by
      simpa [List.filter_eq_nil_iff] using hp
    refine ⟨0, insert_zeros ?_⟩
    rw [he, neg_zero]
    exact Run.nil (by norm_num [Center])

private theorem normalized_or_cheap (rs : List Row) (hs : ∀ a ∈ rs, a.size ≤ 1) :
    (∃ ss, Normalized ss) ∨ ∃ x, Run (Center (56 / 45)) rs x (-x) := by
  let keep := fun a : Row => decide (0 < a.u ∧ 0 < a.v)
  have extend {ls : List Row} {x y : ℝ} (h : Run (Center (56 / 45)) (ls.filter keep) x y) :
      Run (Center (56 / 45)) ls x y := by
    induction ls generalizing x with
    | nil => exact h
    | cons a ls ih =>
      by_cases good : 0 < a.u ∧ 0 < a.v
      · simp only [keep,List.filter_cons,decide_eq_true good,ite_true,run_cons] at h
        obtain ⟨hx,b,hb⟩ := h
        exact .cons hx b (ih hb)
      simp only [keep,List.filter_cons,decide_eq_false good,Bool.false_eq_true,ite_false] at h
      by_cases u : 0 < a.u
      · have v : a.v = 0 := by linarith [a.hv,le_of_not_gt (fun e => good ⟨u,e⟩)]
        apply Run.cons h.start true
        simpa [v] using ih h
      have v : a.u = 0 := by linarith [a.hu]
      apply Run.cons h.start false
      simpa [v] using ih h
  rcases normalized_or_cheap_pos (rs.filter keep) (fun a ha => hs a (List.mem_filter.mp ha).1)
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2) with hn|⟨x,hx⟩
  · exact .inl hn
  exact .inr ⟨x, extend hx⟩

theorem reduce_to_normalized (h : ¬ RingLoadingGoal) : ∃ rs, Normalized rs := by
  by_contra hn
  apply h
  intro m u v hu hv hs
  let f (i : Fin m) : Row := ⟨u i, v i, hu i, hv i⟩
  have hm : ∀ a ∈ List.ofFn f, a.size ≤ 1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hs i
  obtain ⟨bs, hl, hw⟩ := centered_iff.mp ((normalized_or_cheap _ hm).resolve_left hn)
  rw [List.length_ofFn] at hl
  let z (i : Fin m) := (f i).step (bs[i.val]'(by rw [hl]; exact i.isLt))
  have hz : steps (List.ofFn f) bs = List.ofFn z := by
    apply List.ext_getElem (by simp [steps, hl])
    intro i hi hj
    simp [steps, List.getElem_zipWith, z]
  refine ⟨z, fun i => ?_, fun k => ?_⟩
  · simp only [z, Row.step, f]
    split <;> simp
  · have hb := wordCost_le_iff.mp hw k.val (by rw [List.length_ofFn]; omega)
    rw [discrepancy, hz, List.sum_take_ofFn, List.sum_ofFn] at hb
    have eq := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => i.val < k.val) z
    simp only [not_lt] at eq
    rw [← eq, show ∀ x y : ℝ, 2 * x - (x + y) = x - y by intros; ring] at hb
    exact hb


theorem OpenRun.translate {rs : List Row} {x y t B : ℝ} (h : OpenRun InStrip rs x y)
    (ht : |t| ≤ B) : OpenRun (Center (Nval + B)) rs (x + t / 2) (y + t / 2) := by
  induction rs generalizing x with
  | nil => exact congrArg (· + t / 2) (show x = y from h)
  | cons a rs ih =>
    obtain ⟨hx, b, hb⟩ := h
    refine ⟨?_, b, ?_⟩
    · rw [Center, abs_le]
      constructor <;> linarith [hx.bounds.1, hx.bounds.2, (abs_le.mp ht).1, (abs_le.mp ht).2]
    · rw [add_right_comm]
      exact ih hb

theorem Run.translate {rs : List Row} {x y t B : ℝ} (h : Strip rs x y)
    (ht : |t| ≤ B) : Run (Center (Nval + B)) rs (x + t / 2) (y + t / 2) := by
  refine ⟨h.1.translate ht, ?_⟩
  rw [Center, abs_le]
  constructor <;> linarith [h.2.bounds.1, h.2.bounds.2, (abs_le.mp ht).1, (abs_le.mp ht).2]

theorem strip_cost {rs : List Row} {bs : List Bool} {x : ℝ}
    (h : ∀ k ≤ rs.length, InStrip (x + ((steps rs bs).take k).sum)) :
    wordCost rs bs ≤ Nval + |x + (x + (steps rs bs).sum)| := by
  apply wordCost_le_iff.mpr
  intro k hk
  rw [discrepancy, abs_le]
  constructor <;> linarith [(h k hk).bounds.1, (h k hk).bounds.2,
    le_abs_self (x + (x + (steps rs bs).sum)), neg_le_abs (x + (x + (steps rs bs).sum))]

theorem join_cost {a b : List Row} {x p q y : ℝ}
    (ha : Bridge a x p) (hb : Strip b q y) :
    ∃ z, Run (Center (Nval + (|x + y| + |p - q|))) (a ++ b) z (-z) := by
  let m := x + y
  let g := p - q
  have h₁ := ha.2.translate (t := -m - g) (B := |m| + |g|)
    (by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-m) (-g))
  have h₂ := hb.translate (t := -m + g) (B := |m| + |g|)
    (by simpa only [abs_neg] using abs_add_le (-m) g)
  rw [show q + (-m + g) / 2 = p + (-m - g) / 2 by unfold g; ring,
      show y + (-m + g) / 2 = -(x + (-m - g) / 2) by unfold m; ring] at h₂
  exact ⟨_, openRun_append.mpr ⟨_, h₁, h₂.1⟩, h₂.2⟩

theorem two_join_cost_bridges {a b c : List Row} {x p q u v y : ℝ}
    (ha : Bridge a x p) (hb : Bridge b q u) (hc : Strip c v y) (last : Row) (bit : Bool) :
    ∃ z, Run (Center (Nval + (|x + y + last.step bit| + |p - q| + |u - v|)))
      (a ++ b ++ c ++ [last]) z (-z) := by
  let m := x + y + last.step bit
  let g := p - q
  let j := u - v
  let B := |m| + |g| + |j|
  have h₁ := ha.2.translate (t := -m - g - j) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith [neg_le_abs m, le_abs_self m, neg_le_abs g,
      le_abs_self g, neg_le_abs j, le_abs_self j])
  have h₂ := hb.2.translate (t := -m + g - j) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith [neg_le_abs m, le_abs_self m, neg_le_abs g,
      le_abs_self g, neg_le_abs j, le_abs_self j])
  have h₃ := hc.translate (t := -m + g + j) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith [neg_le_abs m, le_abs_self m, neg_le_abs g,
      le_abs_self g, neg_le_abs j, le_abs_self j])
  rw [show q + (-m + g - j) / 2 = p + (-m - g - j) / 2 by unfold g; ring] at h₂
  rw [show v + (-m + g + j) / 2 = u + (-m + g - j) / 2 by unfold j; ring] at h₃
  have hp : Run (Center (Nval + B)) (a ++ b ++ c) (x + (-m - g - j) / 2)
      (y + (-m + g + j) / 2) :=
    ⟨openRun_append.mpr ⟨_, openRun_append.mpr ⟨_, h₁, h₂⟩, h₃.1⟩, h₃.2⟩
  have he : y + (-m + g + j) / 2 + last.step bit = -(x + (-m - g - j) / 2) := by
    unfold m; ring
  have hh := hp.snoc (a := last) bit (by rw [he]; exact hp.start.neg)
  rw [he] at hh
  exact ⟨_, hh⟩

theorem two_join_cost {a b c : List Row} {x p q u v y : ℝ}
    (ha : Bridge a x p) (hb : Strip b q u) (hc : Strip c v y) (last : Row) (bit : Bool) :
    ∃ z, Run (Center (Nval + (|x + y + last.step bit| + |p - q| + |u - v|)))
      (a ++ b ++ c ++ [last]) z (-z) :=
  two_join_cost_bridges ha hb.bridge hc last bit

theorem one_join_cost {a b : List Row} {x p q y : ℝ}
    (ha : Bridge a x p) (hb : Strip b q y) (last : Row) (bit : Bool) :
    ∃ z, Run (Center (Nval + (|x + y + last.step bit| + |p - q|)))
      (a ++ b ++ [last]) z (-z) := by
  simpa using two_join_cost ha hb (Run.nil hb.2) last bit

theorem join_gap {a b : List Row} {x p q : ℝ} (hn : NoCheap (a ++ b) (Nval + hval))
    (ha : Strip a x p) (hb : Strip b q (-x)) : hval < |p - q| := by
  by_contra! h
  obtain ⟨z, hz⟩ := join_cost ha.bridge hb
  apply noCheap_iff.mp hn
  exact ⟨z, run_mono (by simpa using h) hz⟩

structure StripPath (rs : List Row) where
  height : ℕ → ℝ
  mem : ∀ i ≤ rs.length, InStrip (height i)
  step : ∀ i (hi : i < rs.length), ∃ b, height (i+1) = height i + rs[i].step b

namespace StripPath
variable {rs : List Row}

instance : CoeFun (StripPath rs) (fun _ => ℕ → ℝ) := ⟨height⟩

theorem of_run {x y : ℝ} (h : Strip rs x y) :
    ∃ P : StripPath rs, P 0 = x ∧ P rs.length = y := by
  induction rs generalizing x with
  | nil =>
    obtain ⟨rfl, h⟩ := run_nil.mp h
    exact ⟨⟨fun _ => x, fun _ _ => h, by simp⟩, rfl, rfl⟩
  | cons a rs ih =>
    obtain ⟨hx, b, ht⟩ := run_cons.mp h
    obtain ⟨P, h₀, he⟩ := ih ht
    refine ⟨⟨(fun | 0 => x | i+1 => P i), ?_, ?_⟩, rfl, he⟩
    · rintro (_ | i) hi
      · exact hx
      · exact P.mem _ (Nat.le_of_succ_le_succ hi)
    · rintro (_ | i) hi
      · exact ⟨b, h₀⟩
      · exact P.step _ (Nat.lt_of_succ_lt_succ hi)

theorem take (P : StripPath rs) (i : ℕ) (hi : i ≤ rs.length) :
    Strip (rs.take i) (P 0) (P i) := by
  induction i with
  | zero => exact .nil (P.mem 0 hi)
  | succ i ih =>
    obtain ⟨b, hb⟩ := P.step i hi
    rw [List.take_succ_eq_append_getElem hi, hb]
    exact (ih (by omega)).snoc b (by rw [← hb]; exact P.mem _ hi)

theorem drop (P : StripPath rs) (i : ℕ) (hi : i ≤ rs.length) :
    Strip (rs.drop i) (P i) (P rs.length) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [List.drop_length]; exact .nil (P.mem _ le_rfl)
  | of_succ i hi ih =>
    obtain ⟨b, hb⟩ := P.step i hi
    rw [List.drop_eq_getElem_cons hi]
    exact .cons (P.mem i hi.le) b (by rw [← hb]; exact ih)

end StripPath

end C95
