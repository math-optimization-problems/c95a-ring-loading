module

public import C95.TurnEndGap
public import C95.TurnStraddle
public import C95.TurnCompare

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

theorem last_test (hf : B.exitMark = .final) {t y : ℝ}
    (ht : Mesh t) (hy : InStrip y) (h : 29 ≤ C.Phi (t+y)) :
    B.TurnGap t y := by
  have he : B.exitVertex = C.n := by rw [exitVertex, hf]; rfl
  refine ⟨hy, ?_⟩
  intro j hj
  have p := (B.track_prefix ht).append (((B.trackPath t).path (B.track_spec ht).1).take j hj)
  have q := ((B.runBlockBackward y).path (B.backward_spec hy).1).drop j hj
  change Strip _ _ (B.runBlockBackward y).z at q
  rw [B.backward_end] at q
  have e : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      B.blockRows.drop j := by
    rw [List.append_assoc, List.take_append_drop]
    have a := B.split_body
    rw [he, n, List.drop_length, List.append_nil] at a
    exact a
  rw [show Qval - 16 = 29 by norm_num [Qval]]
  exact h.trans_lt (C.splice_one e p.bridge q)

theorem last_offset (hf : B.exitMark = .final) {p v : ℝ}
    (hp : |p| ≤ Qval) (hv : |v| = Qval) {i : ℤ} (hi : |lab i - p| ≤ 14) :
    B.TurnGap (lab i) (v - p) := by
  have hy : InStrip (v - p) := (abs_sub _ _).trans (by linarith)
  apply B.last_test hf (lab_mesh i) hy
  have ha : (31:ℝ) ≤ |lab i + (v-p)| := by
    have a := abs_sub_le v (lab i + (v-p)) 0
    rw [sub_zero, sub_zero, show v - (lab i + (v-p)) = -(lab i - p) by ring, abs_neg] at a
    linarith
  have hb : (31:ℝ) ≤ Hval - |lab i + (v-p)| := by
    rw [show lab i + (v-p) = v + (lab i - p) by ring]
    linarith [abs_add_le v (lab i-p)]
  linarith only [C.phi_lower ha hb]

private theorem test_shift {p v : ℝ} {i : ℤ}
    (hi : |lab i - p| ≤ 14) (g : B.TurnGap (lab i) (v-p)) :
    above (B.Z i) (v-lab i) = above (B.Z i) (v-p) := by
  have h : C.testGap < |B.Z i - (v-p)| := B.turn_far g
  have a := abs_le.mp hi
  have g₀ := C.gap_ge
  unfold above Cuts.ind
  rcases lt_abs.mp h with h | h <;> split <;> split <;> first | rfl | linarith

private theorem start_margin {i : ℤ} {y : ℝ} (g : B.TurnGap (lab i) y) :
    29 < |B.X i - B.runBlockBackward y 0| := by
  have h := g.2 0 (Nat.zero_le _)
  rw [B.track_start, show Qval - 16 = 29 by norm_num [Qval]] at h
  exact h

theorem last_coefficient (hf : B.exitMark = .final) (hm : @GoodMarks C)
    {p v : ℝ} (hp : |p| ≤ Qval) (hv : |v| = Qval) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ i : ℤ,
      |lab i - p| ≤ 14 → |lab (i+1) - p| ≤ 14 →
      above (B.Z (i+1)) (v-lab (i+1)) - above (B.Z i) (v-lab i) =
        B.Kt (i+1) - B.Kt i + c * ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) := by
  obtain ⟨c, hc, h⟩ := B.straddle_all hm (B.runBlockBackward (v-p) 0)
  refine ⟨c, hc, ?_⟩
  intro i hi hj
  have a := B.last_offset hf hp hv hi
  have b := B.last_offset hf hp hv hj
  rw [B.test_shift hi a, B.test_shift hj b, B.turn_order a b (by linarith [C.budget_ge]),
    h i (B.start_margin a) (B.start_margin b)]

def lastValue (i : ℤ) : ℝ := B.endJ i + (period i : ℝ) - 2 * B.Kt i

theorem last_period (i : ℤ) : B.lastValue (i+84) = B.lastValue i + 1 := by
  simp only [lastValue, endJ, lab_period, B.Z_period, B.Kt_period, period_succ,
    Int.cast_add, Int.cast_one]
  ring

theorem last_edges (hf : B.exitMark = .final) (hm : @GoodMarks C)
    (hmono : ∀ a b : ℤ, a + 41 ≤ b → B.sheet a ≤ B.sheet b)
    (i j : ℤ) (hij : i ≤ j) (hd : j-i ≤ 21) (he : i/84 = j/84)
    (hi : i%84 ≠ 83) (hj : j%84 ≠ 83) :
    ∃ c : ℝ, (c = 1 ∨ c = 2) ∧
      B.lastValue (i+1) - B.lastValue i = c * ((B.sheet i : ℝ) - B.sheet (i+1)) ∧
      B.lastValue (j+1) - B.lastValue j = c * ((B.sheet j : ℝ) - B.sheet (j+1)) := by
  let p := (lab i + lab (j+1))/2
  have hp : |p| ≤ Qval := by
    unfold p
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (lab_mesh i).1.2, abs_le.mp (lab_mesh (j+1)).1.2]
  have r : (0:ℝ) ≤ lab j - lab i ∧ lab j - lab i ≤ 24 := by
    have a : 0 ≤ g (j%84) - g (i%84) ∧ g (j%84)-g (i%84) ≤ 24 := by
      have d : i%84 ≤ j%84 ∧ j%84-i%84 ≤ 21 := by omega
      have a : 0 ≤ (j%84)/42-(i%84)/42 ∧ (j%84)/42-(i%84)/42 ≤ 1 := by omega
      unfold g
      constructor <;> linarith
    unfold lab
    exact_mod_cast a
  have d₀ : lab (j+1) - lab i ≤ 28 := by
    have d : 0 ≤ (j+1)%84-i%84 ∧ (j+1)%84-i%84 ≤ 22 := by omega
    have a : g ((j+1)%84)-g (i%84) ≤ 28 := by unfold g; omega
    unfold lab
    exact_mod_cast a
  have e₁ := lab_next hi
  have e₂ := lab_next hj
  obtain ⟨u,hu,hu'⟩ := B.last_coefficient hf hm hp (v:=Qval) (by norm_num [Qval])
  obtain ⟨v,hv,hv'⟩ := B.last_coefficient hf hm hp (v:=-Qval) (by norm_num [Qval])
  have common (m : ℤ) (hcut : m%84 ≠ 83) (a : |lab m - p| ≤ 14)
      (b : |lab (m+1) - p| ≤ 14) :
      B.lastValue (m+1) - B.lastValue m = (u+v) * ((B.sheet m : ℝ) - B.sheet (m+1)) := by
    rw [lastValue, lastValue, endJ, endJ, period_next hcut, add_mul]
    linarith only [hu' m a b, hv' m a b]
  have a := common i hi
    (by unfold p; rw [abs_le]; constructor <;> linarith)
    (by unfold p; rw [abs_le]; constructor <;> linarith)
  have b := common j hj
    (by unfold p; rw [abs_le]; constructor <;> linarith)
    (by unfold p; rw [abs_le]; constructor <;> linarith)
  by_cases h : u+v = 0
  · have hjump (m : ℤ) (hcut : m%84 ≠ 83)
        (hm' : B.lastValue (m+1) - B.lastValue m =
          (u+v) * ((B.sheet m : ℝ) - B.sheet (m+1))) :
        B.lastValue (m+1) - B.lastValue m = 1 * ((B.sheet m : ℝ) - B.sheet (m+1)) := by
      rw [h, zero_mul] at hm'
      have eq : B.sheet (m+1) = B.sheet m := by
        by_contra hn
        apply B.end_jump_nonzero hf hm hmono hcut hn
        rw [lastValue, lastValue, period_next hcut] at hm'
        linarith only [hm']
      rw [hm', eq, sub_self, one_mul]
    exact ⟨1, .inl rfl, hjump i hi a, hjump j hj b⟩
  refine ⟨u+v, ?_, a, b⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num at *

end C95.TwoRefContext.BlockContext
