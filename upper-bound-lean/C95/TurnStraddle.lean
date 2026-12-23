module

public import C95.TurnSuffix

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

private theorem same_side {x y g : ℝ}
    (hx : 29 < |x - g|) (hy : 29 < |y - g|)
    (hxy : g + 29 < x → y < g - 29 → False)
    (hyx : g + 29 < y → x < g - 29 → False) :
    above y g = above x g := by
  rcases lt_abs.mp hx with a | a <;> rcases lt_abs.mp hy with b | b
  · simp only [above, Cuts.ind, ite_eq_left (show g < x by linarith),
      ite_eq_left (show g < y by linarith)]
  · exact (hxy (by linarith) (by linarith)).elim
  · exact (hyx (by linarith) (by linarith)).elim
  · simp only [above, Cuts.ind, ite_eq_right (show ¬ g < x by linarith),
      ite_eq_right (show ¬ g < y by linarith)]

theorem straddle_all (hmarks : @GoodMarks C) (g : ℝ) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ i : ℤ,
      29 < |B.X i - g| → 29 < |B.X (i+1) - g| →
      above (B.X (i+1)) g - above (B.X i) g =
        c * ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) := by
  by_cases ht : ∃ p q : ℤ, g + 29 < B.X p ∧ B.X q < g - 29
  · obtain ⟨p,q,hp,hq⟩ := ht
    have extremes (lo hi : ℤ) (alo : 29 < |B.X lo - g|)
        (ahi : 29 < |B.X hi - g|) (h : B.X lo + B.entMark.width - 58 ≤ B.X hi) :
        B.X lo ≤ g ∧ g < B.X hi := by
      constructor
      · rcases lt_abs.mp alo with a | a <;>
          linarith only [a,h,hq,(abs_le.mp (B.X_distance hi q)).2]
      · rcases lt_abs.mp ahi with a | a <;>
          linarith only [a,h,hp,(abs_le.mp (B.X_distance p lo)).2]
    refine ⟨1, .inr rfl, ?_⟩
    intro i hi hi'
    rw [one_mul]
    by_cases e : B.sheet (i+1) = B.sheet i
    · have d := abs_le.mp (B.X_step hmarks e)
      have eq := same_side hi hi' (by intros; linarith) (by intros; linarith)
      rw [eq, e, sub_self, sub_self]
    have hs := abs_le.mp (B.sheet_step hmarks i)
    rcases (show B.sheet (i+1) = B.sheet i + 1 ∨ B.sheet (i+1) = B.sheet i - 1
        by omega) with h | h
    · have ⟨lo, up⟩ := extremes (i+1) i hi' hi (by linarith only [B.X_drop hmarks h])
      simp only [above, Cuts.ind, ite_eq_right (not_lt.mpr lo), ite_eq_left up,
        h, Int.cast_add, Int.cast_one]
      ring
    · have ⟨lo, up⟩ := extremes i (i+1) hi hi' (B.X_rise hmarks h)
      simp only [above, Cuts.ind, ite_eq_right (not_lt.mpr lo), ite_eq_left up,
        h, Int.cast_sub, Int.cast_one]
      ring
  · refine ⟨0, .inl rfl, ?_⟩
    intro i hi hi'
    have eq := same_side hi hi' (fun a b => ht ⟨i, i+1, a, b⟩)
        (fun a b => ht ⟨i+1, i, a, b⟩)
    rw [eq, sub_self, zero_mul]

theorem straddle_pair (hmarks : @GoodMarks C) {i j : ℤ} {g : ℝ}
    (hi : 29 < |B.X i - g|) (hi' : 29 < |B.X (i+1) - g|)
    (hj : 29 < |B.X j - g|) (hj' : 29 < |B.X (j+1) - g|) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      above (B.X (i+1)) g - above (B.X i) g =
        c * ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) ∧
      above (B.X (j+1)) g - above (B.X j) g =
        c * ((B.sheet j : ℝ) - (B.sheet (j+1) : ℝ)) := by
  obtain ⟨c, hc, edges⟩ := B.straddle_all hmarks g
  exact ⟨c, hc, edges i hi hi', edges j hj hj'⟩

end C95.TwoRefContext.BlockContext
