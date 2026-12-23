module


public import C95.TurnShortEdges

/-
The modular calculations are
adapted from Jing Qian, C95 (2026), revision 0e56915, sections 3 and 6.
MIT license, reproduced in LICENSE.
The endpoint transfer combines the strong span with the real lifts.
-/

@[expose] public section
noncomputable section

namespace C95
namespace TwoRefContext
namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark) {s t : ℝ}

theorem strong_full : ∃ b : Bool, Qval - 12 ≤ R.markSign * R.inc b 2 (Qval - 2) := by
  obtain ⟨b, hb⟩ := R.strong_span .left .right (by norm_num [Qval, Tval])
  have hm := R.outer_margin b
  refine ⟨b, ?_⟩
  rcases R.sign_cases with h | h
  · rw [h, one_mul] at hm ⊢
    rcases lt_abs.mp hb with v|v <;>linarith
  · rw [h, neg_one_mul] at hm ⊢
    rcases lt_abs.mp hb with v|v <;>linarith

theorem strong_rise (hs : Half s) (ht : Half t) (hd : Qval - 4 ≤ t-s)
    (hpos : R.markSign = 1) :
    (R.F s < R.F t ∨ (R.F t-R.F s = R.x t-R.x s ∧ -8 ≤ R.F t-R.F s)) ∧
    (R.G s < R.G t ∨ (R.G t-R.G s = R.x (t-Qval)-R.x (s-Qval) ∧ -8 ≤ R.G t-R.G s)) := by
  have a : s=2 := by linarith [ht.1,hs.1]
  have b : t=Qval-2 := by linarith [ht.1,hs.1]
  subst s t
  constructor
  · rcases R.outer_alternative true with h|h
    · rw [hpos,one_mul] at h
      change R.gutter ≤ R.F (Qval-2)-R.F 2 at h
      left;linarith [R.gutter_pos]
    exact .inr ⟨(h.2.projected (by rw [hpos,one_mul] at h; exact h.1)).symm,(abs_le.mp h.2.bound).1⟩
  rcases R.outer_alternative false with h|h
  · rw [hpos,one_mul] at h
    change R.gutter ≤ R.G (Qval-2)-R.G 2 at h
    left;linarith [R.gutter_pos]
  exact .inr ⟨(h.2.projected (by rw [hpos,one_mul] at h; exact h.1)).symm,(abs_le.mp h.2.bound).1⟩

private theorem turn_cross_arith {σ d f g F G : ℝ}
    (he : σ = 1 ∨ σ = -1)
    (h₀ : |f-g| ≤ d/2+8) (h₁ : |F-G| ≤ d/2+8)
    (h₂ : |f-G| ≤ 42+3*(d/2+3)) (h₃ : |F-g| ≤ 41+3*(d/2+3))
    (hd : d ≤ Tval) (hl : 38 < d → σ*(f-G+σ*(90+d)/2) ≤ 58 ∧ σ*(g-F+σ*(90+d)/2) ≤ 58)
    (hb : 33 ≤ σ*(F-f) ∨ 33 ≤ σ*(G-g)) :
    |f-G+σ*(90+d)/2| ≤ min (d+20) 58 ∧ |g-F+σ*(90+d)/2| ≤ min (d+20) 58 ∧
    (σ = -1 → f-G+σ*(90+d)/2 ≤ d+8 ∧ g-F+σ*(90+d)/2 ≤ d+8) := by
  rw [abs_le] at h₀ h₁ h₂ h₃
  have h : d ≤ 38 ∨ σ*(f-G+σ*(90+d)/2) ≤ 58 ∧ σ*(g-F+σ*(90+d)/2) ≤ 58 := by
    by_cases e : 38 < d
    · exact .inr (hl e)
    exact .inl (le_of_not_gt e)
  rcases he with rfl | rfl <;> rcases h with h | h <;> rcases hb with hb | hb <;>
    simp only [one_mul, neg_one_mul, abs_le, le_min_iff] at hb h ⊢ <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> first | (constructor <;> linarith) | (intro e; constructor <;> linarith)

private theorem turn_cross_bounds :
    |R.F 2 - R.G (Qval-2) + R.markSign * W R.row / 2| ≤ min (k R.row + 20) 58 ∧
    |R.G 2 - R.F (Qval-2) + R.markSign * W R.row / 2| ≤ min (k R.row + 20) 58 ∧
    (R.markSign = -1 → R.F 2 - R.G (Qval-2) + R.markSign * W R.row / 2 ≤ k R.row + 8 ∧
      R.G 2 - R.F (Qval-2) + R.markSign * W R.row / 2 ≤ k R.row + 8) := by
  obtain ⟨b, hb⟩ := R.strong_full
  have strong : 33 ≤ R.markSign*(R.F (Qval-2)-R.F 2) ∨
      33 ≤ R.markSign*(R.G (Qval-2)-R.G 2) := by
    rw [show Qval-12=33 by norm_num [Qval]] at hb
    cases b
    · exact .inr hb
    · exact .inl hb
  refine turn_cross_arith R.sign_cases (R.paired (.full .left))
    (R.paired (.full .right)) ?_ ?_ R.k_le (R.jump_large strong) strong
  · have u21 : Half 21 := ⟨by norm_num [Qval], trivial⟩
    have u24 : Half 24 := ⟨by norm_num [Qval], trivial⟩
    have h₁ := R.pivot_tilted Half.left u21 (.inl ⟨by norm_num [Qval], by norm_num⟩) (by norm_num)
    have h₂ := R.pivot_tilted u24 u21 (.inl ⟨by norm_num [Qval], by norm_num⟩) (by norm_num)
    have h₃ := R.pivot_tilted u24 Half.right (.inl ⟨by norm_num [Qval], by norm_num [Qval]⟩) (by norm_num [Qval])
    have g := abs_sub_le (R.F 2) (R.G 21) (R.G (Qval-2))
    have r := abs_sub_le (R.G 21) (R.F 24) (R.G (Qval-2))
    rw [abs_sub_comm (R.G 21) (R.F 24)] at r
    norm_num [Qval] at h₁ h₂ h₃ g r ⊢
    linarith
  · have h₁ := R.pivot2 Half.right Half.mid (by norm_num [Qval]) (by norm_num [Qval])
    have h₂ := R.pivot2 Half.mid Half.left (by norm_num [Qval]) (by norm_num [Qval])
    have h₃ := R.pivot4 Half.mid Half.mid (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
    have g := abs_sub_le (R.F (Qval-2)) (R.G (Qval/2)) (R.G 2)
    have r := abs_sub_le (R.G (Qval/2)) (R.F (Qval/2)) (R.G 2)
    rw [abs_sub_comm (R.G (Qval/2)) (R.F (Qval/2))] at r
    norm_num [Qval] at h₁ h₂ h₃ g r ⊢
    linarith

theorem jump_zero : |R.V 2 - R.V (-2)| ≤ min (k R.row + 20) 58 := by
  rw [show (-2 : ℝ) = Qval - 2 - Qval by ring, R.V_pos .left, R.V_neg .right,
    sub_sub_eq_add_sub, add_sub_right_comm]
  exact R.turn_cross_bounds.1

theorem jump_wrap : |R.V (-43) + R.markSign * W R.row - R.V 43| ≤ min (k R.row + 20) 58 := by
  rw [show (-43 : ℝ) = 2 - Qval by norm_num [Qval],
    show (43 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right]
  convert R.turn_cross_bounds.2.1 using 2
  ring

theorem jump_upper (hs : R.markSign = -1) :
    R.V 2 - R.V (-2) ≤ k R.row + 8 ∧
    R.V (-43) + R.markSign * W R.row - R.V 43 ≤ k R.row + 8 := by
  have h := R.turn_cross_bounds.2.2 hs
  constructor
  · rw [show (-2 : ℝ) = Qval - 2 - Qval by ring, R.V_pos .left, R.V_neg .right,
      sub_sub_eq_add_sub, add_sub_right_comm]
    exact h.1
  rw [show (-43 : ℝ) = 2 - Qval by norm_num [Qval],
    show (43 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right]
  linarith [h.2]

end RowMark
end TwoRefContext
end C95
