module

public import C95.Sec3_4_Lift

@[expose] public section
noncomputable section
namespace C95.Turn

def g (i : ℤ) := i - 43 + 3 * (i / 42)
def lab (i : ℤ) : ℝ := g (i % 84)
def period (i : ℤ) : ℤ := i / 84
def loc (i : ℤ) : ℝ := g i

private theorem step (i : ℤ) : g i + 1 ≤ g (i + 1) ∧ g (i + 1) ≤ g i + 4 := by
  have d : i / 42 ≤ (i + 1) / 42 ∧ (i + 1) / 42 ≤ i / 42 + 1 := by omega
  unfold g
  constructor <;> linarith

private theorem inc {i j : ℤ} (h : i ≤ j) : g i + (j - i) ≤ g j := by
  have d : i / 42 ≤ j / 42 := by omega
  unfold g
  linarith

private theorem anti (i : ℤ) : g (i + 42) = g i + 45 := by
  have d : (i + 42) / 42 = i / 42 + 1 := by omega
  unfold g
  linarith

private theorem edge {i : ℤ} (h : i % 84 ≠ 83) :
    (g (i % 84) + 1 ≤ g ((i + 1) % 84) ∧ g ((i + 1) % 84) ≤ g (i % 84) + 1) ∨
    (g (i % 84) = -2 ∧ g ((i + 1) % 84) = 2) := by
  rw [show (i + 1) % 84 = i % 84 + 1 by omega]
  by_cases d : i % 84 = 41
  · right; norm_num [d, g]
  have a : (i % 84 + 1) / 42 = (i % 84) / 42 := by omega
  left
  unfold g
  constructor <;> linarith

theorem lab_mesh (i : ℤ) : Mesh (lab i) := by
  have h : 2 ≤ |g (i % 84)| ∧ |g (i % 84)| ≤ 43 := by
    have a : g 0 = -43 ∧ g 41 = -2 ∧ g 42 = 2 ∧ g 83 = 43 := by norm_num [g]
    have hm : 0 ≤ i % 84 ∧ i % 84 ≤ 83 := by omega
    have u := inc hm.1
    have v := inc (show i % 84 ≤ 83 by omega)
    rw [le_abs, abs_le]
    rcases le_or_gt (i % 84) 41 with h | h
    · have y := inc h
      exact ⟨.inr (by linarith), by constructor <;> linarith⟩
    have y := inc (show 42 ≤ i % 84 by omega)
    exact ⟨.inl (by linarith), by constructor <;> linarith⟩
  refine ⟨?_, OnMesh.int _⟩
  change 2 ≤ |lab i| ∧ |lab i| ≤ Qval - 2
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_extreme (i : ℤ) : |lab i| ≤ Qval - 3 ∨ |lab i| = Qval - 2 := by
  have h : |g (i % 84)| ≤ 42 ∨ |g (i % 84)| = 43 := by
    have v : 0 ≤ i % 84 ∧ i % 84 ≤ 83 := by omega
    rw [abs_le, abs_eq (by norm_num : (0 : ℤ) ≤ 43)]
    unfold g
    omega
  unfold lab Qval
  norm_num
  exact_mod_cast h

theorem lab_unroll (i : ℤ) : lab i + (period i : ℝ) * Hval = loc i := by
  have h : g (i % 84) + (i / 84) * 90 = g i := by
    have u : i / 42 = (i % 84) / 42 + 2 * (i / 84) := by omega
    have e : i = i % 84 + 84 * (i / 84) := by omega
    unfold g
    linarith
  unfold lab period Hval loc
  exact_mod_cast h

@[simp] theorem lab_period (i : ℤ) : lab (i + 84) = lab i := by
  unfold lab
  rw [show (i + 84) % 84 = i % 84 by omega]

@[simp] theorem period_succ (i : ℤ) : period (i + 84) = period i + 1 := by
  unfold period
  omega

theorem lab_next {i : ℤ} (h : i % 84 ≠ 83) :
    lab i + 1 ≤ lab (i + 1) ∧ lab (i + 1) ≤ lab i + 4 := by
  have e : g (i % 84) + 1 ≤ g ((i + 1) % 84) ∧ g ((i + 1) % 84) ≤ g (i % 84) + 4 := by
    rw [show (i + 1) % 84 = i % 84 + 1 by omega]
    exact step _
  unfold lab
  exact_mod_cast e

theorem lab_cut {i : ℤ} (h : i % 84 = 83) :
    lab i = 43 ∧ lab (i + 1) = -43 ∧ lab (i + 42) = -2 ∧ lab (i + 1 + 42) = 2 := by
  have h1 : (i + 1) % 84 = 0 := by omega
  have h2 : (i + 42) % 84 = 41 := by omega
  have h3 : (i + 1 + 42) % 84 = 42 := by omega
  norm_num [lab, g, h, h1, h2, h3]

theorem period_next {i : ℤ} (h : i % 84 ≠ 83) : period (i + 1) = period i := by
  unfold period
  omega

theorem period_cut {i : ℤ} (h : i % 84 = 83) : period (i + 1) = period i + 1 := by
  unfold period
  omega

theorem loc_next (i : ℤ) : loc i + 1 ≤ loc (i + 1) ∧ loc (i + 1) ≤ loc i + 4 := by
  have h : g i + 1 ≤ g (i + 1) ∧ g (i + 1) ≤ g i + 4 := step i
  unfold loc
  exact_mod_cast h

theorem loc_strict {i j : ℤ} (h : i < j) : loc i < loc j := by
  have e : g i < g j := by linarith [inc h.le]
  unfold loc
  exact_mod_cast e

theorem loc_near {i j : ℤ} (h : i + 41 ≤ j) (e : j ≤ i + 42) :
    Qval - 4 ≤ loc j - loc i ∧ loc j - loc i ≤ Qval := by
  have a : 41 ≤ g j - g i ∧ g j - g i ≤ 45 := by
    have u := inc e
    have v := inc h
    have z := step (i + 41)
    rw [show i + 41 + 1 = i + 42 by ring] at z
    constructor <;> linarith [anti i]
  rw [show Qval - 4 = (41 : ℝ) by norm_num [Qval]]
  unfold loc Qval
  exact_mod_cast a

theorem loc_far {i j : ℤ} (h : i + 42 ≤ j) (e : j ≤ i + 81) :
    Qval ≤ loc j - loc i ∧ loc j - loc i ≤ 87 := by
  have a : 45 ≤ g j - g i ∧ g j - g i ≤ 87 := by
    have u := inc (show j ≤ i + 42 + 42 by omega)
    constructor <;> linarith [inc h, anti i, anti (i + 42)]
  unfold loc Qval
  exact_mod_cast a

theorem loc_anti (i : ℤ) : loc (i + 42) = loc i + Qval := by
  have h : g (i + 42) = g i + 45 := anti i
  unfold loc Qval
  exact_mod_cast h

theorem lab_anti (i : ℤ) : |lab (i + 42) - lab i| = Qval := by
  have e : |g ((i + 42) % 84) - g (i % 84)| = 45 := by
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 45)]
    by_cases h : i % 84 < 42
    · rw [show (i + 42) % 84 = i % 84 + 42 by omega, anti]
      left; ring
    rw [show i % 84 = (i + 42) % 84 + 42 by omega, anti]
    right; ring
  unfold lab Qval
  exact_mod_cast e

theorem lab_space {i : ℤ} (h : i % 84 ≠ 83) :
    (lab i + 1 ≤ lab (i + 1) ∧ lab (i + 1) ≤ lab i + 1) ∨ (lab i = -2 ∧ lab (i + 1) = 2) := by
  have e : (g (i % 84) + 1 ≤ g ((i + 1) % 84) ∧ g ((i + 1) % 84) ≤ g (i % 84) + 1) ∨
      (g (i % 84) = -2 ∧ g ((i + 1) % 84) = 2) := edge h
  unfold lab
  exact_mod_cast e

theorem lab_pair (i : ℤ) :
    (lab i > 0 ∧ lab (i + 42) = lab i - Qval) ∨
      (lab i < 0 ∧ lab (i + 42) = lab i + Qval) := by
  have a := (lab_mesh i).1
  have b := (lab_mesh (i + 42)).1
  rcases a.cases with ha | ha
  · left
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i + 42)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith
  · right
    rcases b.cases with hb | hb <;>
      rcases le_total (lab (i + 42)) (lab i) with hc | hc
    all_goals
      have h := lab_anti i
      first | rw [abs_of_nonpos (sub_nonpos.mpr hc)] at h
            | rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h
      constructor <;> linarith

theorem lab_split (i : ℤ) :
    (∃ s : ℝ, Half s ∧ lab i = s ∧ lab (i + 42) = s - Qval ∧ period (i + 42) = period i + 1) ∨
    (∃ s : ℝ, Half s ∧ lab i = s - Qval ∧ lab (i + 42) = s ∧ period (i + 42) = period i) := by
  have a := lab_unroll i
  have b := lab_unroll (i + 42)
  rw [loc_anti] at b
  rcases lab_pair i with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    refine ⟨_, Half.of_pos (lab_mesh i) h, rfl, h', ?_⟩
    have ht : (period (i + 42) : ℝ) = (period i : ℝ) + 1 := by linarith
    exact_mod_cast ht
  · right
    refine ⟨_, Half.of_neg (lab_mesh i) h, by ring, h', ?_⟩
    have ht : (period (i + 42) : ℝ) = (period i : ℝ) := by linarith
    exact_mod_cast ht

end C95.Turn
