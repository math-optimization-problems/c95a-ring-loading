module

public import C95.Sec3_4_Lift

/-!
The reusable Walk, propagation, and two-path order lemmas are from
Jing Qian, Sec6_ExitInv.lean, revision 0e56915, lines 943–1135 and
1201–1241 (2026, MIT license, see LICENSE). The cost estimate below
extends the two-join argument in Defs.lean to four pieces.
-/
@[expose] public section
noncomputable section
namespace C95


structure Walk (rs : List Row) where
  height : ℕ → ℝ
  bit : ℕ → Bool
  step : ∀ j (hj : j < rs.length), height (j+1) = height j + rs[j].step (bit j)

namespace Walk
variable {rs : List Row} {a : Row} {x y : ℝ}

instance : CoeFun (Walk rs) (fun _ => ℕ → ℝ) := ⟨height⟩

def z (F : Walk rs) := F rs.length
def Legal (F : Walk rs) := ∀ j ≤ rs.length, InStrip (F j)

def path (F : Walk rs) (hf : F.Legal) : StripPath rs :=
  ⟨F.height, hf, fun j hj => ⟨F.bit j, F.step j hj⟩⟩

def Forward (F : Walk rs) := F.Legal ∧
  ∀ j (hj : j < rs.length), Cuts.Allows rs[j].mid (F j) (F.bit j)
def Backward (G : Walk rs) := G.Legal ∧
  ∀ j (hj : j < rs.length), Cuts.Allows (-rs[j].mid) (G (j+1)) (!(G.bit j))

def countTo (F : Walk rs) : ℕ → ℤ
  | 0 => 0
  | j+1 => F.countTo j + if hj : j < rs.length then
      (if Hval < rs[j].size ∧ F.bit j then 1 else 0) else 0

def K (F : Walk rs) : ℤ := F.countTo rs.length

theorem count_succ (F : Walk rs) (j : ℕ) (hj : j < rs.length) :
    (F.countTo (j+1) : ℝ) = (F.countTo j : ℝ) + countBit rs[j] (F.bit j) := by
  rw [countTo, dite_eq_left hj, Int.cast_add, countBit]
  split <;> simp

theorem count (F G : Walk rs)
    (h : ∀ j (hj : j < rs.length), above (F (j+1)) (G (j+1)) - above (F j) (G j) =
      countBit rs[j] (F.bit j) - countBit rs[j] (G.bit j)) :
    above F.z G.z - above (F 0) (G 0) = (F.K : ℝ) - G.K := by
  suffices ∀ j ≤ rs.length, above (F j) (G j) - above (F 0) (G 0) =
      (F.countTo j : ℝ) - G.countTo j from this _ le_rfl
  intro j hj
  induction j with
  | zero => simp [countTo]
  | succ j ih =>
    rw [F.count_succ j hj, G.count_succ j hj]
    linarith [ih (Nat.le_of_succ_le hj), h j hj]

def nil (x : ℝ) : Walk [] := ⟨fun _ => x, fun _ => false, by simp⟩

def cons (x : ℝ) (b : Bool) (F : Walk rs) (he : F 0 = x + a.step b) : Walk (a :: rs) where
  height | 0 => x | i+1 => F i
  bit | 0 => b | i+1 => F.bit i
  step := by
    rintro (_ | j) hj
    · exact he
    · exact F.step _ (Nat.lt_of_succ_lt_succ hj)

theorem legal_cons {b : Bool} {F : Walk rs} (he : F 0 = x + a.step b)
    (hx : InStrip x) (hf : F.Legal) : (cons x b F he).Legal := by
  rintro (_ | j) hj
  · exact hx
  · exact hf _ (Nat.le_of_succ_le_succ hj)

def greedyBit (a : Row) (x : ℝ) := decide (x < a.mid)

theorem greedy_mono (a : Row) : TwoRefContext.NonIncreasing (greedyBit a) := by
  intro x y h
  simp only [greedyBit, decide_eq_true_eq]
  exact h.trans_lt

def fromStart : (rs : List Row) → (x : ℝ) → {F : Walk rs // F 0 = x}
  | [], x => ⟨nil x, rfl⟩
  | a :: rs, x =>
    let b := greedyBit a x
    let F := fromStart rs (x + a.step b)
    ⟨cons x b F.val F.property, rfl⟩

def forward (rs : List Row) (x : ℝ) := (fromStart rs x).val

theorem forward_start (rs : List Row) (x : ℝ) : forward rs x 0 = x := (fromStart rs x).property

theorem forward_bit (x : ℝ) (j : ℕ) (hj : j < rs.length) :
    (forward rs x).bit j = greedyBit rs[j] (forward rs x j) := by
  induction rs generalizing x j with
  | nil => simp at hj
  | cons a rs ih =>
    rw [forward, fromStart]
    cases j with
    | zero => rfl
    | succ j => exact ih _ j (Nat.lt_of_succ_lt_succ hj)

theorem forward_spec (hd : ∀ a ∈ rs, a.size ≤ Nval) (hx : InStrip x) :
    (forward rs x).Forward := by
  have allows (j : ℕ) (hj : j < rs.length) :
      Cuts.Allows rs[j].mid (forward rs x j) ((forward rs x).bit j) := by
    rw [forward_bit x j hj, greedyBit, Cuts.Allows]
    simp only [decide_eq_true_eq]
    split <;> linarith
  refine ⟨?_, allows⟩
  intro j hj
  induction j with
  | zero => rwa [forward_start]
  | succ j ih =>
    have hstep := Row.greedy (hd _ (List.getElem_mem hj)) (ih (Nat.le_of_succ_le hj))
    have h := allows j hj
    rw [(forward rs x).step j hj]
    cases e : (forward rs x).bit j <;> rw [e] at h
    · exact hstep.2 h
    · exact hstep.1 h

def backward : (rs : List Row) → ℝ → Walk rs
  | [], y => nil y
  | a :: rs, y =>
    let G := backward rs y
    let b := decide (-a.mid ≤ G 0)
    cons (a := a) (G 0 - a.step b) b G (sub_add_cancel ..).symm

theorem backward_end (rs : List Row) (y : ℝ) : (backward rs y).z = y := by
  induction rs with
  | nil => rfl
  | cons a rs ih => rw [backward]; exact ih

theorem backward_spec (hd : ∀ a ∈ rs, a.size ≤ Nval) (hy : InStrip y) :
    (backward rs y).Backward := by
  induction rs with
  | nil => exact ⟨fun _ _ => hy, by simp⟩
  | cons a rs ih =>
    let G := backward rs y
    let b := decide (-a.mid ≤ G 0)
    have hG : G.Backward := ih (fun r hr => hd r (List.mem_cons_of_mem _ hr))
    have hg := Row.backward_greedy (hd a List.mem_cons_self) (hG.1 0 (Nat.zero_le _))
    have h : InStrip (G 0 - a.step b) ∧ Cuts.Allows (-a.mid) (G 0) (!b) := by
      by_cases e : -a.mid ≤ G 0
      · rw [show b = true from decide_eq_true e]
        exact ⟨hg.2 e, e⟩
      · rw [show b = false from decide_eq_false e]
        exact ⟨hg.1 (le_of_not_ge e), le_of_not_ge e⟩
    rw [backward]
    refine ⟨legal_cons _ h.1 hG.1, ?_⟩
    rintro (_ | j) hj
    · exact h.2
    · exact hG.2 _ (Nat.lt_of_succ_lt_succ hj)
end Walk

namespace TwoRefContext
variable {C : TwoRefContext} {B : C.BlockContext} {t u r y x : ℝ}

namespace BlockContext
variable (B : C.BlockContext)

theorem rows_size (a : Row) (ha : a ∈ B.blockRows) : a.size ≤ Nval :=
  (C.normalized.sizes a (List.mem_append_left _
    (List.mem_of_mem_take (List.mem_of_mem_drop ha)))).2

def runBlockGreedy (x : ℝ) := Walk.forward B.blockRows x
def runBlockBackward (y : ℝ) := Walk.backward B.blockRows y

theorem greedy_start (x : ℝ) : B.runBlockGreedy x 0 = x := Walk.forward_start _ _
theorem greedy_spec (hx : InStrip x) : (B.runBlockGreedy x).Forward :=
  Walk.forward_spec B.rows_size hx
theorem backward_end (y : ℝ) : (B.runBlockBackward y).z = y := Walk.backward_end _ _
theorem backward_spec (hy : InStrip y) : (B.runBlockBackward y).Backward :=
  Walk.backward_spec B.rows_size hy

def trackPath (t : ℝ) := B.runBlockGreedy (B.entMark.projection t)

theorem track_start (t : ℝ) : B.trackPath t 0 = B.entMark.projection t := B.greedy_start _
theorem track_prefix (ht : Mesh t) : C.Prefix B.entVertex t (B.trackPath t 0) := by
  rw [B.track_start]; exact B.entMark.prefix_projection ht
theorem track_spec (ht : Mesh t) : (B.trackPath t).Forward :=
  B.greedy_spec (B.entMark.prefix_projection ht).2

theorem count_greedy {F G : Walk B.blockRows} (hf : F.Forward) (hg : G.Backward)
    (gap : ∀ j ≤ B.blockRows.length, C.testGap < |F j - G j|) :
    above F.z G.z - above (F 0) (G 0) = (F.K : ℝ) - G.K := by
  apply Walk.count
  intro j hj
  have g := hg.2 j hj
  have hz := hg.1 (j+1) hj
  have h := gap (j+1) hj
  rw [G.step j hj] at g hz h ⊢
  rw [F.step j hj] at h ⊢
  exact greedy_cross (B.rows_unmarked _ (List.getElem_mem hj)) (hf.1 _ hj.le) hz
    (hf.2 _ hj) g (gap j hj.le) h

end BlockContext


namespace BlockContext
variable (B : C.BlockContext) {v L : ℝ}

theorem forward_upper (ht : Mesh t) (hv : Mesh v) (hL : L ≤ Qval)
    (hl : ∀ j ≤ B.blockRows.length, L < |B.trackPath t j - B.trackPath v j|)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    |B.trackPath t j - B.trackPath v j| < Nval - L := by
  induction j with
  | zero =>
    rw [B.track_start, B.track_start]
    linarith [B.entrance_distance ht hv, B.entrance_width.2]
  | succ j ih =>
    rw [(B.trackPath t).step j hj, (B.trackPath v).step j hj]
    unfold trackPath runBlockGreedy
    rw [Walk.forward_bit _ j hj, Walk.forward_bit _ j hj]
    exact joint_step_bound (B.rows_size _ (List.getElem_mem hj)) (Walk.greedy_mono _)
      (hl j (Nat.le_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))

def CountIdentity (t v : ℝ) : Prop :=
  above (B.trackPath t).z (B.trackPath v).z -
    above (B.entMark.projection t) (B.entMark.projection v) =
      ((B.trackPath t).K : ℝ) - (B.trackPath v).K

theorem forward_compare (ht : Mesh t) (hv : Mesh v)
    (hl : ∀ j ≤ B.blockRows.length, hStar < |B.trackPath t j - B.trackPath v j|) :
    (∀ j ≤ B.blockRows.length, |B.trackPath t j - B.trackPath v j| < Nval - hStar) ∧
      B.CountIdentity t v := by
  have hu := B.forward_upper ht hv (by norm_num [hStar, Qval]) hl
  refine ⟨hu, ?_⟩
  rw [CountIdentity, ← B.track_start t, ← B.track_start v]
  apply Walk.count
  intro j hj
  have h := hl (j+1) hj
  rw [(B.trackPath t).step j hj, (B.trackPath v).step j hj] at h ⊢
  exact forward_cross (B.rows_unmarked _ (List.getElem_mem hj)) (hl j hj.le) h (hu j hj.le)
    ⟨_, Walk.greedy_mono _, Walk.forward_bit _ j hj, Walk.forward_bit _ j hj⟩

end BlockContext

end TwoRefContext

theorem three_join_cost_bridges {a b c d : List Row} {x p q u v r s y : ℝ}
    (ha : Bridge a x p) (hb : Bridge b q u) (hc : Bridge c v r)
    (hd : Strip d s y) (last : Row) (bit : Bool) :
    ∃ z, Run (Center (Nval + (|x + y + last.step bit| + |p - q| + |u - v| + |r - s|)))
      (a ++ b ++ c ++ d ++ [last]) z (-z) := by
  let m := x + y + last.step bit
  let g := p - q
  let j := u - v
  let k := r - s
  let B := |m| + |g| + |j| + |k|
  have hm := abs_le.mp (le_refl |m|)
  have hg := abs_le.mp (le_refl |g|)
  have hj := abs_le.mp (le_refl |j|)
  have hk := abs_le.mp (le_refl |k|)
  have h₁ := ha.2.translate (t := -m - g - j - k) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith only [hm.1, hm.2, hg.1, hg.2, hj.1, hj.2, hk.1, hk.2])
  have h₂ := hb.2.translate (t := -m + g - j - k) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith only [hm.1, hm.2, hg.1, hg.2, hj.1, hj.2, hk.1, hk.2])
  have h₃ := hc.2.translate (t := -m + g + j - k) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith only [hm.1, hm.2, hg.1, hg.2, hj.1, hj.2, hk.1, hk.2])
  have h₄ := hd.translate (t := -m + g + j + k) (B := B) (by
    unfold B
    rw [abs_le]
    constructor <;> linarith only [hm.1, hm.2, hg.1, hg.2, hj.1, hj.2, hk.1, hk.2])
  rw [show q + (-m + g - j - k) / 2 = p + (-m - g - j - k) / 2 by unfold g; ring] at h₂
  rw [show v + (-m + g + j - k) / 2 = u + (-m + g - j - k) / 2 by unfold j; ring] at h₃
  rw [show s + (-m + g + j + k) / 2 = r + (-m + g + j - k) / 2 by unfold k; ring] at h₄
  have hp : Run (Center (Nval + B)) (a ++ b ++ c ++ d) (x + (-m - g - j - k) / 2)
      (y + (-m + g + j + k) / 2) :=
    ⟨openRun_append.mpr ⟨_, openRun_append.mpr ⟨_, openRun_append.mpr
      ⟨_, h₁, h₂⟩, h₃⟩, h₄.1⟩, h₄.2⟩
  have he : y + (-m + g + j + k) / 2 + last.step bit = -(x + (-m - g - j - k) / 2) := by
    unfold m; ring
  have hh := hp.snoc (a := last) bit (by rw [he]; exact hp.start.neg)
  rw [he] at hh
  exact ⟨_, hh⟩

namespace TwoRefContext
variable (C : TwoRefContext)

private theorem minimizing_step_three (s y : ℝ) :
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

theorem splice_three_bridges {a d g e : List Row} {s p q x z w b y : ℝ}
    (he : C.body = a ++ d ++ g ++ e)
    (ha : Bridge a (C.w + s) p) (hd : Bridge d q x)
    (hg : Bridge g z w) (hc : Strip e b y) :
    C.Phi (s+y) < |p-q| + |x-z| + |w-b| := by
  obtain ⟨bit, hb⟩ := C.minimizing_step_three s y
  obtain ⟨v, hv⟩ := three_join_cost_bridges ha hd hg hc C.lastRow bit
  rw [hb, ← he] at hv
  obtain ⟨bs, hl, hw⟩ := centered_iff.mp ⟨v, hv⟩
  have h := noCheap_iff_cost.mp C.no_cheap_word bs hl
  unfold Phi
  linarith

end TwoRefContext
end C95
