module

public import C95.TurnGrid
public import C95.TurnGap

@[expose] public section
noncomputable section

namespace C95
open Turn
namespace TwoRefContext
variable {C : TwoRefContext}

namespace RowMark
variable (R : C.RowMark)

def phase (i : ℤ) := R.VPeriod (lab i) (period i)

theorem phase_mod (i : ℤ) :
    ModW (W R.row) (R.phase i) (R.x (lab i)) :=
  R.VPeriod_mod _ _

theorem phase_next_turn (i : ℤ) :
    R.phase (i + 84) = R.phase i + R.markSign * W R.row := by
  simp only [phase, lab_period, period_succ, VPeriod_succ]

theorem phase_anti (i : ℤ) :
    |R.phase (i + 42) - R.phase i - R.markSign * W R.row / 2| ≤ k R.row / 2 + 8 := by
  rcases lab_split i with ⟨s, hs, hi, hj, hp⟩ | ⟨s, hs, hi, hj, hp⟩
  · have b := R.paired (.full hs)
    norm_num [liftErr, loss] at b
    rw [abs_sub_comm] at b
    rw [phase, phase, VPeriod, VPeriod, hi, hj, hp, R.V_neg hs, R.V_pos hs, Int.cast_add,
      Int.cast_one]
    convert b using 2
    ring
  · have b := R.paired (.full hs)
    norm_num [liftErr, loss] at b
    rw [phase, phase, VPeriod, VPeriod, hi, hj, hp, R.V_neg hs, R.V_pos hs]
    convert b using 2
    ring

theorem phase_decline (h : R.markSign = -1) (i : ℤ) :
    Qval - 8 ≤ R.phase i - R.phase (i + 42) ∧
    R.phase i - R.phase (i + 42) ≤ Qval + k R.row + 8 := by
  have b := R.phase_anti i
  rw [h, neg_one_mul, abs_le] at b
  unfold W at b
  constructor <;> linarith

theorem phase_advance (h : R.markSign = 1) (i : ℤ) :
    Qval - 8 ≤ R.phase (i + 42) - R.phase i ∧
    R.phase (i + 42) - R.phase i ≤ Qval + k R.row + 8 := by
  have b := R.phase_anti i
  rw [h, one_mul, abs_le] at b
  unfold W at b
  constructor <;> linarith

theorem x_anti (i : ℤ) :
    Qval - 8 < |R.x (lab (i + 42)) - R.x (lab i)| ∧
    |R.x (lab (i + 42)) - R.x (lab i)| < Qval + k R.row + 8 := by
  rcases lab_split i with ⟨s, hs, hi, hj, _⟩ | ⟨s, hs, hi, hj, _⟩
  · rw [hi, hj, abs_sub_comm]
    have a := R.antipodal (.full hs)
    unfold W at a
    norm_num [loss] at a
    constructor <;> linarith
  · rw [hi, hj]
    have a := R.antipodal (.full hs)
    unfold W at a
    norm_num [loss] at a
    constructor <;> linarith

def EdgeBounds : Prop :=
  |R.V 2 - R.V (-2)| ≤ min (k R.row + 20) 58 ∧
    |R.V (-43) + R.markSign * W R.row - R.V 43| ≤ min (k R.row + 20) 58

theorem phase_step (h : R.EdgeBounds) (i : ℤ) :
    |R.phase (i + 1) - R.phase i| ≤ k R.row + 20 := by
  by_cases hc : i % 84 = 83
  · obtain ⟨ha, hb, _, _⟩ := lab_cut hc
    rw [phase, phase, VPeriod, VPeriod, ha, hb, period_cut hc, Int.cast_add, Int.cast_one]
    convert (le_min_iff.mp h.2).1 using 2
    ring
  have e := lab_next hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rcases (lab_mesh i).1.cases with hi | hi
  · have sa := Half.of_pos (lab_mesh i) (by linarith)
    have sb := Half.of_pos (lab_mesh (i + 1)) (by linarith)
    rw [R.V_pos sa, R.V_pos sb]
    have b := R.F_bound (.full sb) (.full sa)
      (.inl (by rw [abs_of_nonneg (show 0 ≤ lab (i + 1) - lab i by linarith)]; linarith))
    rw [abs_of_nonneg (show 0 ≤ lab (i + 1) - lab i by linarith)] at b
    norm_num [liftErr, loss] at b
    linarith
  · rcases (lab_mesh (i + 1)).1.cases with hj | hj
    · rw [show lab i = -2 by linarith, show lab (i + 1) = 2 by linarith]
      exact (le_min_iff.mp h.1).1
    · have sa := Half.of_neg (lab_mesh i) (by linarith)
      have sb := Half.of_neg (lab_mesh (i + 1)) (by linarith)
      have ea := R.V_neg sa
      have eb := R.V_neg sb
      rw [add_sub_cancel_right] at ea eb
      rw [ea, eb, sub_sub_sub_cancel_right]
      have b := R.G_bound (.full sb) (.full sa)
        (.inl (by rw [abs_of_nonneg (show 0 ≤ lab (i + 1) + Qval - (lab i + Qval) by linarith)]; linarith))
      rw [abs_of_nonneg (show 0 ≤ lab (i + 1) + Qval - (lab i + Qval) by linarith)] at b
      norm_num [liftErr, loss] at b
      linarith

theorem pivot6 (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (a : s ≤ Qval - 4) (b : 4 ≤ t) (h : |s - t| ≤ 19) :
    |R.F s - R.G t| ≤ |s - t| + (k R.row / 2 + 6) := by
  have low {v : ℝ} (hv : |v| ≤ Qval - 4) : C.Budget C.U_main v 4 := by
    rw [Budget, kappa, U_main, sub_le_comm, le_min_iff, le_min_iff]
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith [C.f_lt, C.f_add_r, C.A_bounds v]
  have h₁ := R.opposite hs.mesh ht.other
    (mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [ht.1]))
    (low (by rw [abs_of_pos hs.pos]; exact a))
    (low (by rw [abs_of_nonpos (by linarith [ht.1] : t - Qval ≤ 0)]; linarith))
  rw [Window.cross_rho (.full hs) (.full ht)] at h₁
  obtain ⟨z, q, hz⟩ : ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧
      |z| ≤ |s - t| + (k R.row / 2 + 6) := by
    unfold RowMark.shifted W at *
    rcases le_total (R.x s) (R.x (t - Qval)) with e | e
    · refine ⟨_, ModW.refl _, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr e)] at h₁
      rw [abs_le]; constructor <;> linarith
    refine ⟨R.x s - (R.x (t - Qval) - (Hval + k R.row) / 2) - (Hval + k R.row),
      ⟨1, by rw [Int.cast_one]; ring⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h₁
    rw [abs_le]; constructor <;> linarith
  have z' := R.nearby (.full hs) (.full ht) (by linarith)
  norm_num [liftErr, loss] at z'
  apply (((R.F_mod s).sub (R.G_mod t)).trans q).unwrap hz
  unfold W
  linarith

theorem stepF (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t = s + 1) : |R.F t - R.F s| ≤ k R.row + 15 := by
  rcases le_total 6 s with a | a
  · have u : Half (s - 3) := ⟨⟨by linarith, by linarith [hs.1]⟩, trivial⟩
    have h := R.pivot2 hs u (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have g := R.pivot2 ht u (by linarith) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ s - (s - 3))] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ t - (s - 3))] at g
    have l := abs_sub_le (R.F t) (R.G (s - 3)) (R.F s)
    rw [abs_sub_comm (R.G _) (R.F s)] at l
    linarith
  rcases le_total 4 s with a' | a'
  · have h := pivot6 R hs ht (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have g := pivot6 R ht ht (by linarith) (by linarith) (by norm_num)
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h
    rw [sub_self, abs_zero] at g
    have l := abs_sub_le (R.F t) (R.G t) (R.F s)
    rw [abs_sub_comm (R.G t) (R.F s)] at l
    linarith
  have u4 : Half 4 := ⟨by norm_num [Qval], trivial⟩
  have h := pivot6 R hs u4 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith [hs.1])
  have g := pivot6 R ht u4 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith [hs.1])
  have l := abs_sub_le (R.F t) (R.G 4) (R.F s)
  rw [abs_sub_comm (R.G 4) (R.F s)] at l
  have h1 : |s - 4| + |t - 4| ≤ 3 := by
    rw [abs_of_nonpos (by linarith : s - 4 ≤ 0)]
    rcases le_total t 4 with f | f
    · rw [abs_of_nonpos (by linarith : t - 4 ≤ 0)]; linarith [hs.1]
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - 4)]; linarith [hs.1]
  linarith

theorem stepG (R : C.RowMark) {s t : ℝ} (hs : Half s) (ht : Half t)
    (d : t = s + 1) : |R.G t - R.G s| ≤ k R.row + 15 := by
  rcases le_total t (Qval - 6) with a | a
  · have u : Half (t + 3) := ⟨⟨by linarith [ht.1], by linarith⟩, trivial⟩
    have h := R.pivot2 u hs (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have g := R.pivot2 u ht (by linarith) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ (t + 3) - s)] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ (t + 3) - t)] at g
    have l := abs_sub_le (R.G t) (R.F (t + 3)) (R.G s)
    rw [abs_sub_comm (R.G t) (R.F _)] at l
    linarith
  rcases le_total t 41 with a' | a'
  · have h := pivot6 R hs ht (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have g := pivot6 R hs hs (by linarith) (by linarith) (by norm_num)
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h
    rw [sub_self, abs_zero] at g
    have l := abs_sub_le (R.G t) (R.F s) (R.G s)
    rw [abs_sub_comm (R.G t) (R.F s)] at l
    linarith
  have u41 : Half 41 := ⟨by norm_num [Qval], trivial⟩
  have h := pivot6 R u41 hs (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith [ht.1])
  have g := pivot6 R u41 ht (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith [ht.1])
  have l := abs_sub_le (R.G t) (R.F 41) (R.G s)
  rw [abs_sub_comm (R.G t) (R.F 41)] at l
  have h1 : |41 - s| + |41 - t| ≤ 3 := by
    rw [abs_of_nonpos (by linarith : 41 - t ≤ 0)]
    rcases le_total s 41 with e | e
    · rw [abs_of_nonneg (by linarith : 0 ≤ 41 - s)]; linarith [ht.1]
    · rw [abs_of_nonpos (by linarith : 41 - s ≤ 0)]; linarith [ht.1]
  linarith

theorem substepV (R : C.RowMark) {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (a : s ≤ t) (d : t ≤ s + 2) {K : ℝ}
    (m : K ≤ 80 ∨ (5 / 3 < C.f ∧ K ≤ 81 - C.r ∧ t = s + 1 ∧ C.CheapEdge s t) ∨
      (K ≤ 84 - (t - s) ∧ t ≤ s + 1 ∧ 7 ≤ |s| ∧ |s| ≤ 38 ∧ 7 ≤ |t| ∧ |t| ≤ 38)) :
    |R.V t - R.V s| ≤ Hval + C.threshold - K := by
  rcases hs.1.cases with h | h
  · have u := Half.of_pos hs (by linarith)
    have v := Half.of_pos ht (by linarith)
    rw [R.V_pos u, R.V_pos v]
    have hAs : C.A s = C.A 1 := by unfold A; rw [ite_eq_left u.pos, ite_eq_left (by norm_num)]
    have hAms : C.A (-s) = C.A (-1) := by
      unfold A; rw [ite_eq_right (by linarith [u.pos]), ite_eq_right (by norm_num)]
    rw [abs_of_pos u.pos, abs_of_pos v.pos] at m
    apply R.end_substep_F u v a d
    rcases m with m | ⟨hf, hk, hsp, hc⟩ | ⟨h1, h2, h3, _, _, h6⟩
    · exact .inl m
    · refine .inr (.inl ⟨hf, hk, hsp, ?_⟩)
      unfold CheapEdge at hc
      rw [abs_of_pos u.pos, abs_of_pos v.pos, min_eq_left a, max_eq_right a, hAs, hAms] at hc
      rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, _⟩ | ⟨c1, c2, _⟩
      · exact .inl ⟨c1, c2⟩
      · exact .inr (.inl ⟨c1, c2⟩)
      · exact .inr (.inr ⟨c1, c2⟩)
    · exact .inr (.inr ⟨by linarith, h3, h6, h2⟩)
  have u := Half.of_neg hs (by linarith)
  have w : t < 0 := by rcases ht.1.cases with j | j <;> linarith
  have v := Half.of_neg ht w
  have x := R.V_neg u
  have y := R.V_neg v
  rw [add_sub_cancel_right] at x y
  rw [x, y, sub_sub_sub_cancel_right]
  have hsneg : s < 0 := by linarith
  have hAs : C.A s = C.A (-1) := by
    unfold A; rw [ite_eq_right hsneg.not_gt, ite_eq_right (by norm_num)]
  have hAms : C.A (-s) = C.A 1 := by
    unfold A; rw [ite_eq_left (by linarith), ite_eq_left (by norm_num)]
  apply R.end_substep_G u v (by linarith) (by linarith)
  rw [abs_of_neg w, abs_of_neg hsneg] at m
  rcases m with m | ⟨hf, hk, hsp, hc⟩ | ⟨h1, h2, _, h4, h5, _⟩
  · exact .inl m
  · refine .inr (.inl ⟨hf, hk, by linarith, ?_⟩)
    unfold CheapEdge at hc
    rw [abs_of_neg hsneg, abs_of_neg w, min_eq_right (by linarith), max_eq_left (by linarith),
      hAs, hAms] at hc
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2, _⟩ | ⟨c1, c2, _⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr (.inl ⟨by linarith, c2⟩)
    · exact .inr (.inr ⟨by linarith, c2⟩)
  · exact .inr (.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)

theorem phase_inner (i : ℤ) (short : |lab i - lab (i + 1)| ≤ 2) :
    |R.phase (i + 1) - R.phase i| ≤ k R.row + 15 := by
  have hc : i % 84 ≠ 83 := by
    intro h
    obtain ⟨l, r, _⟩ := lab_cut h
    rw [l, r] at short
    norm_num at short
  have sp := lab_space hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rw [abs_le] at short
  have he : lab (i + 1) = lab i + 1 := by
    rcases sp with e | ⟨a, b⟩
    · linarith
    · linarith
  rcases (lab_mesh i).1.cases with hi | hi
  · have sa := Half.of_pos (lab_mesh i) (by linarith)
    have sb := Half.of_pos (lab_mesh (i + 1)) (by linarith)
    rw [R.V_pos sa, R.V_pos sb]
    exact R.stepF sa sb he
  have sa := Half.of_neg (lab_mesh i) (by linarith)
  have sb := Half.of_neg (lab_mesh (i + 1)) (by rcases (lab_mesh (i + 1)).1.cases with h | h <;> linarith)
  have a := R.V_neg sa
  have b := R.V_neg sb
  rw [add_sub_cancel_right] at a b
  rw [a, b, sub_sub_sub_cancel_right]
  exact R.stepG sa sb (by linarith)

theorem phase_smooth (i : ℤ) (short : |lab i - lab (i + 1)| ≤ 2) {K : ℝ}
    (m : K ≤ 80 ∨ (5 / 3 < C.f ∧ K ≤ 81 - C.r ∧ C.CheapEdge (lab i) (lab (i + 1))) ∨
      (K ≤ 83 ∧ Middle (lab i) (lab (i + 1)))) :
    |R.phase (i + 1) - R.phase i| ≤ Hval + C.threshold - K := by
  have hc : i % 84 ≠ 83 := by
    intro h
    obtain ⟨l, r, _⟩ := lab_cut h
    rw [l, r] at short
    norm_num at short
  have sp := lab_space hc
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub]
  rw [abs_le] at short
  have he : lab (i + 1) = lab i + 1 := by
    rcases sp with e | ⟨a, b⟩
    · linarith
    · linarith
  exact R.substepV (lab_mesh i) (lab_mesh (i + 1)) (by linarith) (by linarith)
    (m.imp_right (Or.imp (fun ⟨hf, hk, hc⟩ => ⟨hf, hk, he, hc⟩)
      (fun ⟨h1, h2, h3, h4, h5⟩ => ⟨by linarith, by linarith, h2, h3, h4, h5⟩)))

theorem phase_bound (h : R.EdgeBounds) (i : ℤ) :
    |R.phase (i + 1) - R.phase i| ≤ 58 := by
  by_cases hc : i % 84 = 83
  · obtain ⟨ha, hb, _, _⟩ := lab_cut hc
    rw [phase, phase, VPeriod, VPeriod, ha, hb, period_cut hc, Int.cast_add, Int.cast_one]
    convert (le_min_iff.mp h.2).2 using 2
    ring
  by_cases small : |lab i - lab (i + 1)| ≤ 2
  · linarith [R.phase_smooth i small (K := 80) (.inl le_rfl), C.threshold_le]
  have e := lab_space hc
  rw [abs_le] at small
  have pair : lab i = -2 ∧ lab (i + 1) = 2 := by
    rcases e with e | e
    · exact (small (by constructor <;> linarith)).elim
    exact e
  rw [phase, phase, VPeriod, VPeriod, period_next hc, add_sub_add_right_eq_sub, pair.1, pair.2]
  exact (le_min_iff.mp h.1).2

def Rise : Prop := ∀ {s t : ℝ}, Half s → Half t → Qval - 4 ≤ t - s →
    (R.F s < R.F t ∨ (R.F t - R.F s = R.x t - R.x s ∧ -8 ≤ R.F t - R.F s)) ∧
    (R.G s < R.G t ∨ (R.G t - R.G s = R.x (t - Qval) - R.x (s - Qval) ∧ -8 ≤ R.G t - R.G s))

theorem phase_rising (hp : R.markSign = 1) (hr : R.Rise)
    {i j : ℤ} (lo : i + 41 ≤ j) (hi : j ≤ i + 42) :
    R.phase i < R.phase j ∨ (R.phase j - R.phase i = R.x (lab j) - R.x (lab i) ∧ -8 ≤ R.phase j - R.phase i) := by
  have d := loc_near lo hi
  have ei := lab_unroll i
  have ej := lab_unroll j
  rw [phase, phase, VPeriod, VPeriod, hp, mul_one, mul_one]
  have hk := R.k_le
  have h0 := R.k_nonneg
  by_cases a : period j = period i
  · rw [a] at ej ⊢
    rw [add_lt_add_iff_right]
    have b : Qval - 4 ≤ lab j - lab i ∧ lab j - lab i ≤ Qval := by
      constructor <;> linarith
    rcases (lab_mesh i).1.cases with si | si
    · have h₁ := Half.of_pos (lab_mesh i) (by linarith)
      have h₂ := Half.of_pos (lab_mesh j) (by linarith)
      rw [R.V_pos h₁, R.V_pos h₂]
      rcases (hr h₁ h₂ b.1).1 with g | g
      · exact .inl g
      right; constructor <;> linarith
    · have h₁ := Half.of_neg (lab_mesh i) (by linarith)
      have e₁ := R.V_neg h₁
      rw [add_sub_cancel_right] at e₁
      rw [e₁]
      rcases (lab_mesh j).1.cases with sj | sj
      · have h₂ := Half.of_pos (lab_mesh j) (by linarith)
        rw [R.V_pos h₂, hp, one_mul]
        have e := R.nearby (.full h₂) (.full h₁) (abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [abs_of_nonpos (show lab j - (lab i + Qval) ≤ 0 by linarith), abs_le] at e
        norm_num [liftErr, loss] at e
        left; unfold W
        linarith
      · have h₂ := Half.of_neg (lab_mesh j) (by linarith)
        have e₂ := R.V_neg h₂
        rw [add_sub_cancel_right] at e₂
        rw [e₂]
        rcases (hr h₁ h₂ (by linarith)).2 with g | g
        · exact .inl (sub_lt_sub_right g _)
        rw [add_sub_cancel_right, add_sub_cancel_right] at g
        right; constructor <;> linarith
  · have a' : period j = period i + 1 := by unfold period at *; omega
    rw [a', Int.cast_add, Int.cast_one] at ej ⊢
    have b : lab j + Qval ≤ lab i := by linarith
    have h₁ := Half.of_pos (lab_mesh i) (by
      rcases (lab_mesh j).1.cases with sj | sj <;> linarith)
    have h₂ := Half.of_neg (lab_mesh j) (by
      rcases (lab_mesh i).1.cases with si | si <;> linarith)
    have e₂ := R.V_neg h₂
    rw [add_sub_cancel_right] at e₂
    rw [R.V_pos h₁, e₂, hp, one_mul]
    have e := R.nearby (.full h₁) (.full h₂) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg (show 0 ≤ lab i - (lab j + Qval) by linarith), abs_le] at e
    norm_num [liftErr, loss] at e
    left; unfold W
    linarith

end RowMark
end TwoRefContext
end C95
