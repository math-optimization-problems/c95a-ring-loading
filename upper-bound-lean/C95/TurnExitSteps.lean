module

public import C95.TurnRecover

@[expose] public section
noncomputable section

namespace C95.TwoRefContext
open Turn
variable {C : TwoRefContext} {R : C.RowMark}

private theorem short_limits (R : C.RowMark) (h : tau R.row ≤ -3) :
    |R.F 2-R.G 2| ≤ k R.row/2+4 ∧ |R.F 43-R.G 43| ≤ k R.row/2+4 := by
  let p := R.F 2-R.G 2
  let q := R.G (Qval-2)-R.F (Qval-2)
  have hp : |p| ≤ k R.row/2+8 := R.paired (.full .left)
  have hq : |q| ≤ k R.row/2+8 := by
    unfold q;rw [abs_sub_comm];exact R.paired (.full .right)
  have mp : ModW (W R.row) p (R.x 2 - R.x (2-Qval) + W R.row/2) := by
    unfold p
    convert (R.F_mod 2).sub (R.G_mod 2) using 1
    unfold RowMark.shifted
    ring
  have mq : ModW (W R.row) q (R.x (Qval-2-Qval) - R.x (Qval-2) + W R.row/2) := by
    exact ((R.G_mod (Qval-2)).sub (R.F_mod (Qval-2))).trans
      ⟨-1,by rw [Int.cast_neg,Int.cast_one]; unfold RowMark.shifted; ring⟩
  have rs : rho (2 - (2-Qval)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  have rt : rho (Qval-2-Qval - (Qval-2)) = Qval := by
    rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
  refine ⟨(R.small_signed Half.left.mesh Half.left.other (by norm_num) (by norm_num [Qval])
    rs hp mp).1 h,?_⟩
  rw [abs_sub_comm,show (43:ℝ)=Qval-2 by norm_num [Qval]]
  exact (R.small_signed Half.right.other Half.right.mesh (by norm_num [Qval])
    (by norm_num [Qval]) rt hq mq).1 h

private theorem substantial {w u z : ℝ} (hw : 105 < w) (lo : w+35 < u)
    (hi : u < 147) (m : ModW w (-u) z) (h : z ≤ 8) : z ≤ -35 := by
  by_contra! h'
  have e : ModW w (w-u) z := ModW.trans ⟨1,by rw [Int.cast_one]; ring⟩ m
  have eq := e.eq_of_lt (by rw [abs_lt];constructor <;>linarith)
  linarith

private theorem paired_budget4 (R : C.RowMark) {s : ℝ} (hs : Half s)
    (h1 : C.Budget C.U_main s 4) (h2 : C.Budget C.U_main (s - Qval) 4) :
    |R.F s - R.G s| ≤ k R.row / 2 + 6 := by
  have hop : s * (s - Qval) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.pos.le (by linarith [hs.1])
  have h₁ := R.opposite hs.mesh hs.other hop h1 h2
  rw [(Window.full hs).cross_rho (.full hs), sub_self, abs_zero, sub_zero] at h₁
  obtain ⟨z, q, hz⟩ : ∃ z, ModW (W R.row) (R.x s - R.shifted s) z ∧
      |z| ≤ k R.row / 2 + 6 := by
    unfold RowMark.shifted W at *
    rcases le_total (R.x s) (R.x (s - Qval)) with e | e
    · refine ⟨_, ModW.refl _, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr e)] at h₁
      rw [abs_le]; constructor <;> linarith
    refine ⟨R.x s - (R.x (s - Qval) - (Hval + k R.row) / 2) - (Hval + k R.row),
      ⟨1, by rw [Int.cast_one]; ring⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h₁
    rw [abs_le]; constructor <;> linarith
  have z' := R.paired (.full hs)
  norm_num [liftErr, loss] at z'
  apply (((R.F_mod s).sub (R.G_mod s)).trans q).unwrap hz
  unfold W
  linarith [R.k_le]

private theorem long_limit_pos (R : C.RowMark) (hs : R.markSign = -1)
    (h15 : 15 < tau R.row) (pos : Bool) (hl : R.row.size < R.excGap pos)
    {z y : ℝ} (hy : C.Suffix (R.idx + 1) z y) (ho : C.Outer (small (!pos)) y)
    (hg : |R.input (large pos) + R.row.step pos - z| ≤ R.row.size)
    (hsize : R.row.size < Nval - Qval) :
    if pos then R.F 43 - R.F 2 ≤ -35 else R.G 43 - R.G 2 ≤ -35 := by
  have wd : W R.row = R.row.size := by
    unfold W k; rw [abs_of_pos (by linarith : 0 < tau R.row)]; unfold tau; ring
  have hw : 105 < W R.row := by unfold tau at h15; linarith
  have low : W R.row + 35 < R.excGap pos := by
    by_contra! bad
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hsize
  have a := C.fixed_main R.hi.le (small_mesh pos) (large_mesh pos)
  rw [exc_rho, ← R.abs_excGap] at a
  have h : R.excGap pos < 147 := by linarith [le_abs_self (R.excGap pos)]
  have l := R.outer_margin pos
  obtain ⟨f, g, _⟩ := R.modular_data wd
  cases pos
  · simp only [Bool.false_eq_true, ite_false]
    refine substantial hw low h ?_ ?_
    · norm_num [RowMark.excGap, face, large, small, Qval, neg_sub]; exact g
    norm_num [RowMark.inc, RowMark.lift, hs, Qval] at l; linarith
  · simp only [ite_true]
    refine substantial hw low h ?_ ?_
    · norm_num [RowMark.excGap, face, large, small, Qval]; convert f using 2; ring
    norm_num [RowMark.inc, RowMark.lift, hs, Qval] at l; linarith

theorem RowMark.exit_wrap_le35_of_largeA (R : C.RowMark) (hs : R.markSign = -1)
    (h15 : 15 < tau R.row) (h18 : tau R.row ≤ 18)
    (pos : Bool) (hl : R.row.size < R.excGap pos) (hA : 3.5 < C.A (large pos))
    {z y : ℝ} (hy : C.Suffix (R.idx + 1) z y) (ho : C.Outer (small (!pos)) y)
    (hg : |R.input (large pos) + R.row.step pos - z| ≤ R.row.size)
    (hsize : R.row.size < Nval - Qval) :
    R.V 43 + W R.row - R.V (-43) ≤ 35 := by
  have hk : k R.row ≤ 18 := by rw [k, abs_of_pos (by linarith : 0 < tau R.row)]; exact h18
  have htot : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2 * C.f := C.total_deficit
  have hAother : C.A (large (!pos)) < 1 ∧ 2 * C.r < 1 := by
    have hpos_b := (C.P_pos.mem C.n le_rfl).bounds
    have hneg_b := (C.P_neg.mem C.n le_rfl).bounds
    cases pos <;> norm_num [A, large, Qval] at hA ⊢ <;>
      exact ⟨by linarith [C.f_lt], by linarith [C.f_add_r]⟩
  have hlim := long_limit_pos R hs h15 pos hl hy ho hg hsize
  have v := R.V_neg Half.left
  have f := R.V_pos Half.right
  rw [hs] at v
  norm_num [Qval] at v f
  have w : W R.row = Hval + k R.row := rfl
  cases pos
  · simp only [Bool.false_eq_true, ite_false] at hlim
    have hb43 : C.Budget C.U_main (Qval - 2) 4 := by
      have hA43 : C.A (Qval - 2) < 1 := by simpa [large] using hAother.1
      have h43abs : |Qval - 2| = 43 := by norm_num [Qval]
      have hQ : Qval = 45 := rfl
      have hq : qval = 41 := rfl
      rw [Budget, kappa, U_main, sub_le_comm, le_min_iff, le_min_iff, h43abs]
      exact ⟨by norm_num, by linarith only [C.f_lt],
        by linarith only [hQ, hA43], by linarith only [hq, hA43, hAother.2]⟩
    have hbm2 : C.Budget C.U_main (Qval - 2 - Qval) 4 := by
      have h2 := C.inner_budget (t := Qval - 2 - Qval) (by norm_num [Qval])
      exact ⟨by norm_num, h2.2.trans (by norm_num)⟩
    have hp := abs_le.mp (paired_budget4 R Half.right hb43 hbm2)
    norm_num [Qval] at hp
    linarith
  · simp only [ite_true] at hlim
    have hbm43 : C.Budget C.U_main (2 - Qval) 4 := by
      have hAeq : 2 - Qval = large (!true) := by norm_num [large, Qval]
      have hA43 : C.A (2 - Qval) < 1 := hAeq ▸ hAother.1
      have h43abs : |2 - Qval| = 43 := by norm_num [Qval]
      have hQ : Qval = 45 := rfl
      have hq : qval = 41 := rfl
      rw [Budget, kappa, U_main, sub_le_comm, le_min_iff, le_min_iff, h43abs]
      exact ⟨by norm_num, by linarith only [C.f_lt],
        by linarith only [hQ, hA43], by linarith only [hq, hA43, hAother.2]⟩
    have hb2 : C.Budget C.U_main 2 4 := by
      have h2 := C.inner_budget (t := 2) (by norm_num [Qval])
      exact ⟨by norm_num, h2.2.trans (by norm_num)⟩
    have hp := abs_le.mp (paired_budget4 R Half.left hb2 hbm43)
    linarith

private theorem x_sub_modW (R : C.RowMark) (wd : W R.row = R.row.size) (s t : ℝ) :
    ModW (W R.row) (R.x s - R.x t) (R.input s - R.input t) := by
  unfold RowMark.x projVal
  rw [wd]
  unfold Row.size
  cases projBit R.row (R.input s) <;> cases projBit R.row (R.input t) <;>
    simp only [Row.step_up, Row.step_down]
  · exact ⟨0, by simp only [Int.cast_zero]; ring⟩
  · exact ⟨-1, by simp only [Int.cast_neg, Int.cast_one]; ring⟩
  · exact ⟨1, by simp only [Int.cast_one]; ring⟩
  · exact ⟨0, by simp only [Int.cast_zero]; ring⟩

theorem RowMark.exit_zero_le35_of_short_side (R : C.RowMark) (hs : R.markSign = -1)
    (h15 : 15 < tau R.row) (h18 : tau R.row ≤ 18) (h36 : |R.V (-2) - R.V 2| ≤ 36)
    (pos : Bool) (hl : R.row.size < R.excGap pos)
    {z y : ℝ} (hy : C.Suffix (R.idx + 1) z y) (ho : C.Outer (small (!pos)) y)
    (hg : |R.input (large pos) + R.row.step pos - z| ≤ R.row.size)
    (hsize : R.row.size < Nval - Qval)
    (hside : if pos then R.row.u < 11 else R.row.v < 11) :
    R.V (-2) - R.V 2 ≤ 35 := by
  have h8 : Hval + 8 < R.row.size := by unfold tau at h15; linarith
  have wd : W R.row = R.row.size := by
    unfold W k; rw [abs_of_pos (by linarith : 0 < tau R.row)]; unfold tau; ring
  have hw_lo : 105 < W R.row := by unfold tau at h15; linarith
  have hw_hi : W R.row ≤ 108 := by unfold tau at h18; linarith
  have hlow : W R.row + qval - 4 - C.f ≤ R.excGap pos := by
    by_contra! bad
    exact R.no_large_decrease pos hl (by linarith) hy ho hg hsize
  have hfix := C.fixed_main R.hi.le (small_mesh pos) (large_mesh pos)
  rw [exc_rho, ← R.abs_excGap] at hfix
  have hhi : R.excGap pos < 147 := by linarith [le_abs_self (R.excGap pos)]
  have hm2_m : Mesh (-2) := by rw [show (-2 : ℝ) = small false by norm_num [small]]; exact small_mesh false
  have h2_m : Mesh 2 := by rw [show (2 : ℝ) = small true by norm_num [small]]; exact small_mesh true
  have hm43_m : Mesh (-43) := by rw [show (-43 : ℝ) = large false by norm_num [large, Qval]]; exact large_mesh false
  have h43_m : Mesh 43 := by rw [show (43 : ℝ) = large true by norm_num [large, Qval]]; exact large_mesh true
  have hdiff : 78 - C.f < R.input 2 - R.input (-2) ∧ R.input 2 - R.input (-2) < 106 := by
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at hside
      have h43 : R.excGap false = R.input (-43) - R.input (-2) := by
        unfold RowMark.excGap
        simp only [face, large, small, Bool.false_eq_true, ite_false]
        rw [show (-Qval + 2 : ℝ) = -43 by norm_num [Qval]]
      rw [h43] at hlow hhi
      have hm2 := (R.mem hm2_m).bounds
      have h2 := (R.mem h2_m).bounds
      have hm43 := (R.mem hm43_m).bounds
      have h43_ge : 50 ≤ R.input (-43) := by linarith [C.f_lt]
      have hjd := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf (-43)) (indexOf 2)
      rw [index_val hm43_m, index_val h2_m] at hjd
      have hjd' := hjd (C.inner_budget (by norm_num [Qval])) (opposite_direction (by norm_num))
      have hr : rho (2 - (-43)) = Qval := by rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
      rw [hr] at hjd'
      change Qval - (2 + 2) < |R.input (-43) - R.input 2| ∧ _ at hjd'
      have hgt : 41 < R.input (-43) - R.input 2 := by
        rcases lt_abs.mp hjd'.1 with a | a <;> linarith
      have hsh : |R.input (-43) - R.input 2| ≤ R.row.size :=
        R.short8 h8 hm43_m h2_m (by norm_num [Across, Qval])
      have hsh' : R.input (-43) - R.input 2 ≤ R.row.size := (le_abs_self _).trans hsh
      have hleg : R.row.Legal (R.input 2) true := by
        rw [Row.Legal, Row.step_up, InStrip, abs_le]
        constructor <;> linarith [R.row.hv]
      have hctl : C.Controlled C.U_main (R.idx + 1) 2 (R.input 2 + R.row.step true) := by
        rw [Controlled, gap, Row.step_up, abs_le]
        have hown := ((C.own 2).mem (R.idx + 1) R.hi).bounds
        have hkap := (C.kappa_bounds h2_m.1 C.main_valid).2.2
        norm_num at hkap
        constructor <;> linarith [R.row.hv]
      have hsep := C.lower_separation (i := R.idx + 1) R.hi h2_m.1 C.main_valid
        (C.prefix_step R.hi (R.controlled h2_m).path hleg)
        hctl (C.inner_budget (by norm_num [Qval]))
        (C.bridge_step R.hi (R.controlled hm43_m).path false)
        (h2_m.1.dist hm43_m.1)
        (opposite_direction (by norm_num))
      change rho (2 - (-43)) - (2 + 2) <
        |R.input (-43) + R.row.step false - (R.input 2 + R.row.step true)| at hsep
      rw [hr, Row.step_down, Row.step_up] at hsep
      have hlt : R.input (-43) - R.input 2 < W R.row - 41 := by
        unfold Row.size at wd hsh'
        rcases lt_abs.mp hsep with a | a <;> linarith
      exact ⟨by linarith, by linarith⟩
    · simp only [ite_true] at hside
      have h43 : R.excGap true = R.input 2 - R.input 43 := by
        unfold RowMark.excGap
        simp only [face, large, small, ite_true]
        rw [show (Qval - 2 : ℝ) = 43 by norm_num [Qval]]
        ring
      rw [h43] at hlow hhi
      have hm2 := (R.mem hm2_m).bounds
      have h2 := (R.mem h2_m).bounds
      have h43m := (R.mem h43_m).bounds
      have h43_le : R.input 43 ≤ -50 := by linarith [C.f_lt]
      have hjd := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf 43) (indexOf (-2))
      rw [index_val h43_m, index_val hm2_m] at hjd
      have hjd' := hjd (C.inner_budget (by norm_num [Qval])) (opposite_direction (by norm_num))
      have hr : rho ((-2) - 43) = Qval := by rw [rho_eq_abs (by norm_num [Qval])]; norm_num [Qval]
      rw [hr] at hjd'
      change Qval - (2 + 2) < |R.input 43 - R.input (-2)| ∧ _ at hjd'
      have hgt : 41 < R.input (-2) - R.input 43 := by
        rcases lt_abs.mp hjd'.1 with a | a <;> linarith
      have hsh : |R.input (-2) - R.input 43| ≤ R.row.size :=
        R.short8 h8 hm2_m h43_m (by norm_num [Across, Qval])
      have hsh' : R.input (-2) - R.input 43 ≤ R.row.size := (le_abs_self _).trans hsh
      have hleg : R.row.Legal (R.input (-2)) false := by
        rw [Row.Legal, Row.step_down, InStrip, abs_le]
        constructor <;> linarith [R.row.hu]
      have hctl : C.Controlled C.U_main (R.idx + 1) (-2) (R.input (-2) + R.row.step false) := by
        rw [Controlled, gap, Row.step_down, abs_le]
        have hown := ((C.own (-2)).mem (R.idx + 1) R.hi).bounds
        have hkap := (C.kappa_bounds hm2_m.1 C.main_valid).2.2
        norm_num at hkap
        constructor <;> linarith [R.row.hu]
      have hsep := C.lower_separation (i := R.idx + 1) R.hi hm2_m.1 C.main_valid
        (C.prefix_step R.hi (R.controlled hm2_m).path hleg)
        hctl (C.inner_budget (by norm_num [Qval]))
        (C.bridge_step R.hi (R.controlled h43_m).path true)
        (hm2_m.1.dist h43_m.1)
        (opposite_direction (by norm_num))
      change rho ((-2) - 43) - (2 + 2) <
        |R.input 43 + R.row.step true - (R.input (-2) + R.row.step false)| at hsep
      rw [hr, Row.step_down, Row.step_up] at hsep
      have hlt : R.input (-2) - R.input 43 < W R.row - 41 := by
        unfold Row.size at wd hsh'
        rcases lt_abs.mp hsep with a | a <;> linarith
      exact ⟨by linarith, by linarith⟩
  have hmod : ModW (W R.row) (R.V (-2) - R.V 2) (W R.row - (R.input 2 - R.input (-2))) := by
    have hv := R.V_neg Half.right
    have hf := R.V_pos Half.left
    rw [hs] at hv
    norm_num [Qval] at hv
    have hm1 : ModW (W R.row) (R.G (Qval - 2) - R.F 2 + W R.row / 2) (R.x (-2) - R.x 2) := by
      have a := (R.G_mod (Qval - 2)).sub (R.F_mod 2)
      unfold RowMark.shifted at a
      norm_num [Qval] at a ⊢
      obtain ⟨m, hm⟩ := a
      exact ⟨m, by linarith⟩
    have hm2 := hm1.trans (x_sub_modW R wd (-2) 2)
    obtain ⟨m, hm⟩ := hm2
    have hv' : R.V (-2) = R.G (Qval - 2) + W R.row / 2 := by
      rw [show R.G (Qval - 2) = R.G 43 by norm_num [Qval]]; linarith
    exact ⟨m - 1, by
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← hm, hv', hf]
      ring⟩
  have heq := hmod.eq_of_lt (by
    rw [abs_lt]
    have h36' := abs_le.mp h36
    constructor <;> linarith [C.f_lt])
  linarith [C.f_lt]

namespace BlockContext
variable (B : C.BlockContext)
private theorem long_limit (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hs : R.markSign = -1) (high : 16 < tau R.row) :
    R.F 43-R.F 2 ≤ -35 ∨ R.G 43-R.G 2 ≤ -35 := by
  have hd : Hval+16 < R.row.size := by unfold tau at high;linarith
  obtain ⟨pos,hl,_⟩ := B.exit_decrease hexit hd
  obtain ⟨z,y,hy,ho,hg,hsize⟩ := B.extra_strip hexit hd pos hl
  have h := long_limit_pos R hs (by linarith) pos hl hy ho hg hsize
  cases pos
  · exact .inr h
  · exact .inl h

private theorem exit_jumps (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) :
    |R.V 2-R.V (-2)| ≤ 36 ∧ |R.V (-43)+R.markSign*W R.row-R.V 43| ≤ 36 := by
  have hs : R.markSign = -1 := by
    have e := B.exit_neg
    rw [hexit] at e
    exact e
  have line := R.jump_upper hs
  have v := R.V_neg Half.right
  have v' := R.V_neg Half.left
  have f := R.V_pos Half.right
  have f' := R.V_pos Half.left
  rw [hs] at v v' line ⊢
  norm_num [Qval] at v v' f line
  have w : W R.row = Hval + k R.row := rfl
  have p2 := R.paired (.full Half.left)
  have p43 := R.paired (.full Half.right)
  norm_num [liftErr, loss, Qval] at p2 p43
  rw [abs_le] at p2 p43
  by_cases sm : k R.row ≤ 16
  · obtain ⟨b, hb⟩ := R.strong_full
    cases b <;> norm_num [RowMark.inc, RowMark.lift, hs, Qval] at hb <;>
      rw [abs_le, abs_le] <;> norm_num <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  by_cases short : tau R.row ≤ -16
  · obtain ⟨b, hb⟩ := R.strong_full
    obtain ⟨x, y⟩ := short_limits R (by linarith)
    rw [abs_le] at x y
    cases b <;> norm_num [RowMark.inc, RowMark.lift, hs, Qval] at hb <;>
      rw [abs_le, abs_le] <;> norm_num <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have high : 16 < tau R.row := by
    unfold k at sm; rcases lt_abs.mp (lt_of_not_ge sm) with h | h <;> linarith
  have top : k R.row ≤ 18 := by
    rw [k, abs_of_pos (by linarith : 0 < tau R.row)]
    exact B.exit_eighteen hexit
  rcases B.long_limit hexit hs high with h | h <;> rw [abs_le, abs_le] <;> norm_num <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem exit_steps (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : |R.phase (i+1)-R.phase i| ≤ 36 := by
  by_cases hc : i % 84 = 83
  · obtain ⟨ha,hb,_,_⟩ := lab_cut hc
    rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,ha,hb,period_cut hc,Int.cast_add,Int.cast_one]
    convert (B.exit_jumps hexit hd).2 using 2
    ring
  rcases lab_space hc with h|⟨a,b⟩
  · exact (R.phase_inner i (by rw [abs_le];constructor <;>linarith)).trans (by linarith)
  rw [RowMark.phase,RowMark.phase,RowMark.VPeriod,RowMark.VPeriod,period_next hc,add_sub_add_right_eq_sub,a,b]
  exact (B.exit_jumps hexit hd).1
end BlockContext
end C95.TwoRefContext
