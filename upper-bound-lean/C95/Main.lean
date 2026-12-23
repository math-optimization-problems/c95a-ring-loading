module

public import C95.TurnFinal
public import C95.Routing

@[expose] public section

namespace C95

theorem ring_loading_upper_bound : RingLoadingGoal := by
  by_contra h
  obtain ⟨rs, hnorm⟩ := reduce_to_normalized h
  obtain ⟨C, _⟩ := exists_two_references hnorm
  exact no_two_ref_context C

theorem ring_loading_56_45
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 56 / 45 :=
  ring_loading_upper_bound m u v hu hv hd

theorem ring_loads_56_45
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e, Ring.load s t a b e ≤ Ring.load s t u v e + (56 / 45) * D :=
  Ring.roundRouting (c:=56/45) (by norm_num) ring_loading_56_45 s t u v D hD hst hu hv hcap

end C95
