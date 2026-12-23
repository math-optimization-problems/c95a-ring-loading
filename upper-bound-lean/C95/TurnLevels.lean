module

public import C95.Defs


@[expose] public section
noncomputable section
namespace C95.Turn

private theorem changeWindow (n : ℤ → ℤ)
    (hn : ∀ i, n (i + 84) = n i + 1)
    (hs : ∀ i, |n (i + 1) - n i| ≤ 1)
    (hm : ∀ i j, i + 41 ≤ j → n i ≤ n j) :
    ∃ s : ℤ, (∀ j : ℤ, s ≤ j → j ≤ s + 84 → n s ≤ n j ∧ n j ≤ n s + 1) ∧
      ∀ j : ℤ, s + 42 ≤ j → j ≤ s + 84 → n j = n s + 1 := by
  have hrise : ∃ i : ℕ, n 0 < n ((i : ℤ) - 40) := by
    refine ⟨124, ?_⟩
    rw [show ((124 : ℕ) : ℤ) - 40 = 0 + 84 by omega, hn]
    omega
  let q : ℤ := (Nat.find hrise : ℤ) - 40
  have hq : n 0 < n q := Nat.find_spec hrise
  have before (i : ℤ) (hi : i < q) : n i ≤ n 0 := by
    by_cases low : i < -40
    · exact hm i 0 (by omega)
    · have eq : ((i + 40).toNat : ℤ) - 40 = i := by omega
      have small : (i + 40).toNat < Nat.find hrise := by unfold q at hi; omega
      have h := Nat.find_min hrise small
      rw [eq] at h
      omega
  have hprev := before (q - 1) (by omega)
  have hstep := abs_le.mp (hs (q - 1))
  rw [show q - 1 + 1 = q by omega] at hstep
  have hq0 : n (q - 1) = n 0 := by omega
  have hq1 : n q = n (q - 1) + 1 := by omega
  have htrans (i : ℤ) : n i = n (i - 84) + 1 := by
    simpa only [sub_add_cancel] using hn (i - 84)
  have upper (i : ℤ) (hi : i ≤ q - 1 + 84) : n i ≤ n (q - 1) + 1 := by
    have h := before (i - 84) (by omega)
    have := htrans i
    omega
  refine ⟨q - 1, ?_, ?_⟩
  · intro j hj hj'
    refine ⟨?_, upper j hj'⟩
    have h := hm (q - 84) j (by omega)
    have := htrans q
    omega
  · intro j hj hj'
    have h := hm q j (by omega)
    have := upper j hj'
    omega

theorem cleanHalf (n : ℤ → ℤ)
    (hn : ∀ i, n (i + 84) = n i + 1)
    (hs : ∀ i, |n (i + 1) - n i| ≤ 1)
    (hm : ∀ i j, i + 41 ≤ j → n i ≤ n j) :
    ∃ i : ℤ, ∀ j : ℤ, i ≤ j → j < i + 42 → n (j + 1) = n j := by
  obtain ⟨s, _, flat⟩ := changeWindow n hn hs hm
  refine ⟨s + 42, ?_⟩
  intro j hj hj'
  exact (flat (j + 1) (by omega) (by omega)).trans (flat j hj (by omega)).symm

private theorem descend (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b)
    (step : ∀ i : ℤ, a ≤ i → i < b → f (i + 1) ≤ f i) :
    f b ≤ f a := by
  have aux (k : ℕ) : a + k ≤ b → f (a + k) ≤ f a := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      rw [Nat.cast_succ, ← add_assoc] at h ⊢
      exact le_trans (step (a + k) (by omega) (by omega)) (ih (by omega))
  have h : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [h] using aux (b - a).toNat (by omega)

variable (n : ℤ → ℤ) (B : ℤ → ℝ)
    (ho : ∀ i j : ℤ, i ≤ j → j - i ≤ 21 → i / 84 = j / 84 →
      i % 84 ≠ 83 → j % 84 ≠ 83 →
      ∃ c : ℝ, (c = 1 ∨ c = 2) ∧
        B (i + 1) - B i = c * ((n i : ℝ) - n (i + 1)) ∧
        B (j + 1) - B j = c * ((n j : ℝ) - n (j + 1)))

include ho in
private theorem ordinaryRun {a b : ℤ} (hab : a ≤ b) (hshort : b - a ≤ 22)
    (hperiod : a / 84 = b / 84) (hlevel : n a ≤ n b) :
    B b - B a ≤ (n a : ℝ) - n b := by
  let good (i : ℤ) (c : ℝ) := B (i + 1) - B i = c * ((n i : ℝ) - n (i + 1))
  have uniform : ∃ c : ℝ, (c = 1 ∨ c = 2) ∧ ∀ i : ℤ, a ≤ i → i < b → good i c := by
    by_cases all : ∀ i : ℤ, a ≤ i → i < b → good i 1
    · exact ⟨1, Or.inl rfl, all⟩
    push Not at all
    obtain ⟨i, hi, hi', fail⟩ := all
    refine ⟨2, Or.inr rfl, ?_⟩
    intro j hj hj'
    have pair : ∃ c : ℝ, (c = 1 ∨ c = 2) ∧ good i c ∧ good j c := by
      rcases le_total i j with hij | hji
      · exact ho i j hij (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨c, hc, gj, gi⟩ := ho j i hji (by omega) (by omega) (by omega) (by omega)
        exact ⟨c, hc, gi, gj⟩
    obtain ⟨c, hc, gi, gj⟩ := pair
    rcases hc with rfl | rfl
    · exact (fail gi).elim
    · exact gj
  obtain ⟨c, hc, he⟩ := uniform
  have down := descend (fun i => B i + c * (n i : ℝ)) hab (by
    intro i hi hi'
    have edge := he i hi hi'
    unfold good at edge
    linarith)
  have levels : (n a : ℝ) ≤ n b := by exact_mod_cast hlevel
  rcases hc with rfl | rfl <;> linarith

theorem terminalHalf (n : ℤ → ℤ) (B : ℤ → ℝ)
    (hn : ∀ i, n (i + 84) = n i + 1)
    (hs : ∀ i, |n (i + 1) - n i| ≤ 1)
    (hm : ∀ i j, i + 41 ≤ j → n i ≤ n j)
    (hB : ∀ i, B (i + 84) = B i + 1)
    (ho : ∀ i j : ℤ, i ≤ j → j - i ≤ 21 → i / 84 = j / 84 →
      i % 84 ≠ 83 → j % 84 ≠ 83 →
      ∃ c : ℝ, (c = 1 ∨ c = 2) ∧
        B (i + 1) - B i = c * ((n i : ℝ) - n (i + 1)) ∧
        B (j + 1) - B j = c * ((n j : ℝ) - n (j + 1)))
    (hx : ∀ i : ℤ, i % 84 = 83 → n (i + 1) = n i → B (i + 1) - B i ≤ 1) :
    ∃ i : ℤ, ∀ j : ℤ, i ≤ j → j < i + 42 →
      n (j + 1) = n j ∧ j % 84 ≠ 83 := by
  obtain ⟨s, range, flat⟩ := changeWindow n hn hs hm
  have fixed (i : ℤ) (hi : s + 42 ≤ i) (hi' : i < s + 84) : n (i + 1) = n i :=
    (flat (i + 1) (by omega) (by omega)).trans (flat i hi (by omega)).symm
  by_cases cross : s / 84 = (s + 42) / 84
  ·
    obtain ⟨lo, hi⟩ := range (s + 21) (by omega) (by omega)
    have finish := flat (s + 42) (by omega) (by omega)
    have first := ordinaryRun n B ho (a := s) (b := s + 21)
      (by omega) (by omega) (by omega) lo
    have second := ordinaryRun n B ho (a := s + 21) (b := s + 42)
      (by omega) (by omega) (by omega) (by omega)
    rw [finish, Int.cast_add, Int.cast_one] at second
    have tail := descend (fun i => B i - ((i / 84 : ℤ) : ℝ))
        (a := s + 42) (b := s + 84) (by omega) (by
      intro i hi hi'
      have same := fixed i hi hi'
      by_cases cut : i % 84 = 83
      · rw [show (i + 1) / 84 = i / 84 + 1 by omega, Int.cast_add, Int.cast_one]
        linarith [hx i cut same]
      · obtain ⟨c, _, e, _⟩ := ho i i le_rfl (by omega) rfl cut cut
        rw [same, sub_self, mul_zero] at e
        rw [show (i + 1) / 84 = i / 84 by omega]
        linarith)
    rw [hB, show (s + 84) / 84 = s / 84 + 1 by omega,
        Int.cast_add, Int.cast_one, ← cross] at tail
    exfalso
    linarith
  · refine ⟨s + 42, ?_⟩
    intro j hj hj'
    exact ⟨fixed j hj (by omega), by omega⟩

end C95.Turn
