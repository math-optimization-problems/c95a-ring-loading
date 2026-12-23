module
public import C95.Interval

namespace RingLoading
public section

theorem discrepancy_bound (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.val < k.val, z i) -
          (∑ i : Fin m with k.val ≤ i.val, z i)| ≤ 56 / 45 := by
  exact C95.ring_loading_56_45 m u v hu hv hd

theorem round_edges {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hst : ∀ i, s i < t i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e : Fin n,
        (∑ i : Fin m, if s i ≤ e ∧ e < t i then a i else b i) ≤
          (∑ i : Fin m, if s i ≤ e ∧ e < t i then u i else v i) + (56 / 45) * D := by
  exact C95.ring_loads_56_45 s t u v D hD hst hu hv hd

theorem catalogue_interval :
    let A : Set ℝ := {c | ∀ m : ℕ, 1 ≤ m → ∀ u v : Fin m → ℝ,
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
      ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
        ∀ k : Fin (m + 1),
          |(∑ i : Fin m with i.val < k.val, z i) -
            (∑ i : Fin m with k.val ≤ i.val, z i)| ≤ c}
    IsLeast A (sInf A) ∧ (9:ℝ)/8 ≤ sInf A ∧ sInf A ≤ (56:ℝ)/45 ∧
      (229:ℝ)/184 - 56/45 = 1/8280 := by
  exact ⟨C95.Interval.attained, C95.Interval.lower C95.Interval.attained.1,
    C95.Interval.attained.2 C95.Interval.upper, by norm_num⟩

end
end RingLoading
