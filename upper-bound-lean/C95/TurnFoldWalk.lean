module

public import C95.Sec2_Splices

@[expose] public section
noncomputable section
namespace C95.TwoRefContext

variable (C : TwoRefContext) {i : ℕ} {p t s z x y K : ℝ}

def FoldRoute (i : ℕ) (z y K : ℝ) : Prop :=
  ∃ (a b : List Row) (x v : ℝ), C.body.drop i = a ++ b ∧
    Strip a z x ∧ Strip b v y ∧ |x-v| ≤ K

theorem fold_plain (h : C.Suffix i z y) : C.FoldRoute i z y 0 := by
  exact ⟨[], _, z, z, rfl, .nil h.start, h, by simp⟩

theorem fold_prepend (hi : i < C.n) (hz : InStrip z) (b : Bool)
    (h : C.FoldRoute (i+1) (z + C.body[i].step b) y K) : C.FoldRoute i z y K := by
  obtain ⟨a, d, x, v, he, ha, hd, hk⟩ := h
  exact ⟨C.body[i] :: a, d, x, v, by rw [List.drop_eq_getElem_cons hi, he]; rfl,
    .cons hz b ha, hd, hk⟩

theorem fold_bridge (hp : C.Bridged i s p) (h : C.FoldRoute i z y K) :
    C.Phi (s+y) < |p-z| + K := by
  obtain ⟨a, d, x, v, he, ha, hd, hk⟩ := h
  have eq : C.body = C.body.take i ++ a ++ d := by
    rw [List.append_assoc, ← he, List.take_append_drop]
  exact (C.splice_two eq hp ha hd).trans_le (add_le_add le_rfl hk)

def FoldCost (i : ℕ) (t z B : ℝ) : Prop :=
  ∃ (y K : ℝ), C.FoldRoute i z y K ∧ Qval - B + K ≤ C.Phi (t+y)

theorem fold_cost_plain {B : ℝ} (h : C.Suffix i z y) (he : Qval-B ≤ C.Phi (t+y)) :
    C.FoldCost i t z B := ⟨_, 0, C.fold_plain h, by simpa using he⟩

theorem fold_cost_shift {B D : ℝ} (h : C.FoldCost i t z B) (hs : |s-t| ≤ D) :
    C.FoldCost i s z (B+D) := by
  obtain ⟨y, K, hr, hb⟩ := h
  have l := C.phi_lipschitz (s+y) (t+y)
  rw [add_sub_add_right_eq_sub] at l
  exact ⟨_, _, hr, by linarith [(abs_le.mp l).1]⟩

theorem fold_cost_weaken {B D : ℝ} (h : C.FoldCost i t z B) (hb : B ≤ D) :
    C.FoldCost i t z D := by
  obtain ⟨y, K, hr, hc⟩ := h
  exact ⟨_, _, hr, by linarith⟩

private theorem fold_between {z p d : ℝ} (hp : InStrip p) (hz : InStrip z)
    (hd : |d| ≤ |z-p|) (hs : (0 ≤ d ∧ p ≤ z) ∨ (d ≤ 0 ∧ z ≤ p)) :
    InStrip (p+d) := by
  rw [InStrip, abs_le]
  rcases hs with a | a
  · rw [abs_of_nonneg a.1, abs_of_nonneg (sub_nonneg.mpr a.2)] at hd
    constructor <;> linarith [hp.bounds, hz.bounds]
  · rw [abs_of_nonpos a.1, abs_of_nonpos (sub_nonpos.mpr a.2)] at hd
    constructor <;> linarith [hp.bounds, hz.bounds]

private theorem fold_side {w p q z d : ℝ} (h : Hval < |z-p|) (h' : Hval < |w-q|)
    (hs : |(w-q)-(z-p)| ≤ Nval)
    (he : (0 ≤ d ∧ p ≤ z) ∨ (d ≤ 0 ∧ z ≤ p)) :
    (0 ≤ d ∧ q ≤ w) ∨ (d ≤ 0 ∧ w ≤ q) := by
  rw [abs_le] at hs
  rcases he with he | he
  · left
    refine ⟨he.1, ?_⟩
    rcases lt_abs.mp h with a | a <;> rcases lt_abs.mp h' with b | b <;> linarith
  · right
    refine ⟨he.1, ?_⟩
    rcases lt_abs.mp h with a | a <;> rcases lt_abs.mp h' with b | b <;> linarith

private theorem fold_diff (hi : i < C.n) (b : Bool) (t z : ℝ) :
    |(z + C.body[i].step b - C.own t (i+1)) - (z - C.own t i)| ≤ Nval := by
  have hb := (C.size_bounds i hi).2
  rw [C.ref_step t hi, abs_le]
  unfold Row.size at hb
  cases b <;> cases e : C.refBit t i hi <;>
    simp only [Row.step_down, Row.step_up] <;> constructor <;> linarith [C.body[i].hu, C.body[i].hv]

def FoldTranslate (i : ℕ) (z t K : ℝ) : Prop :=
  ∀ d : ℝ, |d| ≤ Nval-K →
    ((0 ≤ d ∧ C.own t i ≤ z) ∨ (d ≤ 0 ∧ z ≤ C.own t i)) →
    C.Suffix i (C.own t i + d) (C.own t C.n + d)

theorem fold_walk (hi : i ≤ C.n) (t : ℝ) (hz : InStrip z) (hk : K ≤ Qval) :
    C.FoldRoute i z (C.own t C.n) K ∨
    (∃ y, C.Suffix i z y ∧ C.gap C.n t y ≤ Nval-K) ∨
    (Nval-K < C.gap i t z ∧ C.FoldTranslate i z t K ∧
      ∃ y, C.Suffix i z y ∧ C.gap C.n t y ≤ C.gap i t z) := by
  induction hi using Nat.decreasingInduction generalizing z with
  | self =>
    have h : C.Suffix C.n z z := by
      rw [Suffix, n, List.drop_length]
      exact .nil hz
    rcases le_or_gt (C.gap C.n t z) (Nval-K) with hc | hc
    · exact .inr (.inl ⟨z,h,hc⟩)
    refine .inr (.inr ⟨hc, ?_, z, h, le_rfl⟩)
    intro d hd hs
    unfold Suffix
    rw [show C.body.drop C.n = [] from List.drop_length]
    exact .nil (fold_between ((C.own t).mem _ le_rfl) hz (hd.trans hc.le) hs)
  | of_succ i hi ih =>
    rcases le_or_gt (C.gap i t z) K with hw | hw
    · exact .inl ⟨[], _, z, C.own t i, rfl, .nil hz, (C.own t).drop i hi.le, hw⟩
    let B := min K (Nval - C.gap i t z)
    have hB : B < C.gap i t z := (min_le_left _ _).trans_lt hw
    have hu : C.gap i t z ≤ Nval - B := by
      unfold B
      linarith [min_le_right K (Nval - C.gap i t z)]
    obtain ⟨b, hlegal, _, hg⟩ := C.follow_step hi hz hB hu
    let w := z + C.body[i].step b
    have hw' : InStrip w := hlegal
    have cons {y} (h : C.Suffix (i+1) w y) : C.Suffix i z y := by
      rw [Suffix, List.drop_eq_getElem_cons hi]
      exact .cons hz b h
    rcases ih hw' with hm | ⟨y, hy, he⟩ | ⟨hbig, ht, y, hy, he⟩
    · exact .inl (C.fold_prepend hi hz b hm)
    · exact .inr (.inl ⟨y, cons hy, he⟩)
    change C.gap (i+1) t w ≤ Nval - B at hg
    have hm : B = Nval - C.gap i t z := by
      apply min_eq_right
      by_contra! h
      rw [show B = K from min_eq_left h.le] at hg
      linarith
    rw [hm] at hg
    have hc : Nval-K < C.gap i t z := by linarith
    refine .inr (.inr ⟨hc, ?_, y, cons hy, by linarith⟩)
    intro d hd hs
    have hside := fold_side (z:=z) (w:=w) (p:=C.own t i) (q:=C.own t (i+1))
      (by change Hval < C.gap i t z; linarith)
      (by change Hval < C.gap (i+1) t w; linarith)
      (C.fold_diff hi b t z) hs
    have hmem := fold_between ((C.own t).mem i hi.le) hz (hd.trans hc.le) hs
    rw [Suffix, List.drop_eq_getElem_cons hi]
    refine Run.cons hmem (C.refBit t i hi) ?_
    rw [add_right_comm, ← C.ref_step t hi]
    exact ht d hd hside

end C95.TwoRefContext
