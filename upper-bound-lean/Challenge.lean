module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# An upper bound for the Schrijver–Seymour–Winkler ring loading constant

For each demand one may choose the first arc or its complement.
Changing a split (u, v) to (u+v, 0) adds v on the first arc, while
changing it to (0, u+v) adds -u there. On the other arc the sign reverses.

The first theorem is the signed sequence formulation of problem 95a.
We include both endpoint cuts. The second theorem concerns actual
routings on a cycle. Edges are indexed by their initial vertices,
and the first arc runs from s i up to, but excluding, t i.
-/
namespace RingLoading
public section

/-- One rounding works for every cut of any finite sequence of real splits. -/
theorem discrepancy_bound (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.val < k.val, z i) -
          (∑ i : Fin m with k.val ≤ i.val, z i)| ≤ 56 / 45 := by
  sorry

/-- Demands have size at most D. From any fractional routing, route each
demand along one of its two arcs, bounding the increase on each edge. -/
theorem round_edges {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hst : ∀ i, s i < t i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e : Fin n,
        (∑ i : Fin m, if s i ≤ e ∧ e < t i then a i else b i) ≤
          (∑ i : Fin m, if s i ≤ e ∧ e < t i then u i else v i) + (56 / 45) * D := by
  sorry

/-- The infimum in problem 95a is admissible. Its lower bound uses the
known 12-term example. The last equality gives the drop from 229/184. -/
theorem catalogue_interval :
    let A : Set ℝ := {c | ∀ m : ℕ, 1 ≤ m → ∀ u v : Fin m → ℝ,
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
      ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
        ∀ k : Fin (m + 1),
          |(∑ i : Fin m with i.val < k.val, z i) -
            (∑ i : Fin m with k.val ≤ i.val, z i)| ≤ c}
    IsLeast A (sInf A) ∧ (9:ℝ)/8 ≤ sInf A ∧ sInf A ≤ (56:ℝ)/45 ∧
      (229:ℝ)/184 - 56/45 = 1/8280 := by
  sorry

end
end RingLoading
