module

public import C95.Main
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace C95.Interval

def ends : List (ℕ × ℕ) → ℤ → List ℤ
  | [], p => if |p| < 18 then [p] else []
  | (u, v) :: r, p =>
    if |p| < 18 then ends r (p - 2 * u) ++ ends r (p + 2 * v) else []

private theorem reaches (r : List (ℕ × ℕ)) (p : ℤ)
    (y : Fin r.length → ℤ)
    (hy : ∀ i, y i = (r.get i).2 ∨ y i = -((r.get i).1 : ℤ))
    (ok : ∀ k ≤ r.length, |p + 2 * ((List.ofFn y).take k).sum| < 18) :
    p + 2 * (List.ofFn y).sum ∈ ends r p := by
  have hp : |p| < 18 := by simpa using ok 0 (Nat.zero_le _)
  induction r generalizing p with
  | nil => simp [ends, hp]
  | cons a r ih =>
    obtain ⟨u,v⟩ := a
    let tail (i : Fin r.length) := y i.succ
    have grow : List.ofFn y = y 0 :: List.ofFn tail := List.ofFn_succ
    have ht : ∀ i, tail i = (r.get i).2 ∨ tail i = -((r.get i).1 : ℤ) := fun i =>
      hy i.succ
    have path : ∀ k ≤ r.length,
        |p + 2 * y 0 + 2 * ((List.ofFn tail).take k).sum| < 18 := by
      intro k hk
      have h := ok (k + 1) (by simpa using hk)
      rw [grow, List.take_succ_cons, List.sum_cons, mul_add, ← add_assoc] at h
      exact h
    have next := ih (p + 2 * y 0) tail ht path (by simpa using path 0 (Nat.zero_le _))
    rw [grow, List.sum_cons, mul_add, ← add_assoc, ends, ite_eq_left hp, List.mem_append]
    rcases hy 0 with pos | neg
    · change y 0 = (v : ℤ) at pos
      rw [pos] at next ⊢
      exact Or.inr next
    · change y 0 = -(u : ℤ) at neg
      rw [neg, mul_neg, ← sub_eq_add_neg] at next ⊢
      exact Or.inl next

def block : List (ℕ × ℕ) := [(4,4),(5,11),(12,2),(8,8),(2,12),(11,5)]
def sample := block ++ block

private theorem certificate :
    ∀ n ∈ List.range 35, -((n : ℤ) - 17) ∉ ends sample (n - 17) := by
  decide +kernel

noncomputable section

def admissible : Set ℝ := {c | ∀ m : ℕ, 1 ≤ m → ∀ u v : Fin m → ℝ,
  (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
  ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
    ∀ k : Fin (m + 1),
      |(∑ i : Fin m with i.val < k.val, z i) -
        (∑ i : Fin m with k.val ≤ i.val, z i)| ≤ c}

theorem lower : (9:ℝ) / 8 ∈ lowerBounds admissible := by
  intro c hc
  by_contra! h
  let u := fun i => ((sample.get i).1 : ℝ) / 16
  let v := fun i => ((sample.get i).2 : ℝ) / 16
  have cap : ∀ i, (sample.get i).1 + (sample.get i).2 ≤ 16 := by decide +kernel
  obtain ⟨z,hz,bound⟩ := hc sample.length (by decide) u v
    (by intro i; unfold u; positivity) (by intro i; unfold v; positivity)
    (by
      intro i
      have r : ((sample.get i).1 : ℝ) + (sample.get i).2 ≤ 16 := by exact_mod_cast cap i
      unfold u v
      linarith)
  have pick (i : Fin sample.length) :
      ∃ a : ℤ, (a = (sample.get i).2 ∨ a = -((sample.get i).1 : ℤ)) ∧ (a:ℝ) = 16 * z i := by
    rcases hz i with eq|eq
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [eq,Int.cast_natCast]
      unfold v
      ring
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [eq,Int.cast_neg,Int.cast_natCast]
      unfold u
      ring
  choose y hy yz using pick
  let p := -(List.ofFn y).sum
  have ok (k : ℕ) (hk : k ≤ sample.length) :
      |p + 2 * ((List.ofFn y).take k).sum| < 18 := by
    have b := bound ⟨k, Nat.lt_succ_of_le hk⟩
    have eq := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin sample.length => i.val < k) z
    simp only [not_lt] at eq
    have r : |((p : ℤ) : ℝ) + 2 * (((List.ofFn y).take k).sum : ℝ)| < 18 := by
      unfold p
      rw [List.sum_ofFn, List.sum_take_ofFn]
      simp only [Int.cast_neg, Int.cast_sum, yz, ← Finset.mul_sum]
      rw [← eq, abs_lt]
      rcases abs_le.mp b with ⟨l,r⟩
      constructor <;> linarith
    exact_mod_cast r
  have hp : |p| < 18 := by simpa using ok 0 (Nat.zero_le _)
  rw [abs_lt] at hp
  have outside := certificate (p + 17).toNat (List.mem_range.mpr (by omega))
  rw [show ((p + 17).toNat : ℤ) - 17 = p by omega] at outside
  apply outside
  rw [show -p = p + 2 * (List.ofFn y).sum by unfold p; ring]
  exact reaches sample p y hy ok

theorem upper : (56:ℝ) / 45 ∈ admissible := fun m _ => ring_loading_56_45 m

theorem attained : IsLeast admissible (sInf admissible) := by
  classical
  refine ⟨?_, fun _ hc => csInf_le ⟨_, lower⟩ hc⟩
  intro m hm u v hu hv hd
  let f (b : Fin m → Bool) (i : Fin m) := if b i then v i else -u i
  let cost (b : Fin m → Bool) (k : Fin (m+1)) :=
    |(∑ i : Fin m with i.val < k.val, f b i) - (∑ i : Fin m with k.val ≤ i.val, f b i)|
  by_contra fail
  have bad (b : Fin m → Bool) : ∃ k, sInf admissible < cost b k := by
    by_contra! good
    apply fail
    refine ⟨f b, ?_,good⟩
    intro i
    unfold f
    split <;> simp
  choose cut worse using bad
  obtain ⟨b,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun d => cost d (cut d))
    Finset.univ_nonempty
  apply (not_le_of_gt (worse b))
  apply le_csInf (show admissible.Nonempty from ⟨_,upper⟩)
  intro c hc
  obtain ⟨z,hz,ok⟩ := hc m hm u v hu hv hd
  let d (i : Fin m) := decide (z i = v i)
  have h : f d = z := by
    funext i
    by_cases h : z i = v i
    · simp [f,d,h]
    · simp only [f,d,decide_eq_true_eq,ite_eq_right h]
      exact ((hz i).resolve_left h).symm
  apply (hmin d (Finset.mem_univ _)).trans
  unfold cost
  rw [h]
  exact ok (cut d)

end
end C95.Interval
end
