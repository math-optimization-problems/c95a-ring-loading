module

public import C95.TurnMoving
public import C95.TurnExitSteps
public import C95.TurnInputs
public import C95.TurnTranslate

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext) {R : C.RowMark}

private theorem as_pair {i : ℤ} {s : ℝ}
    (h : ∀ b, B.FoldPair R.row.size (lab i) (lab (i+1)) (R.x s - R.row.step b)) :
    B.MovingPair R.row.size i (R.x s + R.row.u) ∧
    B.MovingPair R.row.size i (R.x s + R.row.u - R.row.size) := by
  constructor
  · have a := h false
    rw [Row.step_down, sub_neg_eq_add] at a
    exact a
  · rw [Row.size, show R.x s + R.row.u - (R.row.u + R.row.v) = R.x s - R.row.v by ring]
    exact h true

private theorem gap_geom {W L M X Y P : ℝ} (l : 90 ≤ W) (u : W ≤ 110)
    (rx : Rep (W-90) P X L) (ry : Rep (W-90) P Y M)
    (lo : 25 < |M-L|) (hi : |M-L| ≤ 36) (bad : X-L ≠ Y-M) :
    54 ≤ |X-Y| ∧ |X-Y| ≤ 85 := by
  obtain ⟨px,qx,m,hx⟩ := rx
  obtain ⟨py,qy,n,hy⟩ := ry
  rw [show Hval+(W-90)=W by ring] at hx hy
  have e : X-Y+(M-L) = ((m-n:ℤ):ℝ)*W := by rw [Int.cast_sub,sub_mul];linarith
  rw [abs_le] at hi
  have b : -2 < ((m-n:ℤ):ℝ) ∧ ((m-n:ℤ):ℝ) < 2 := by
    constructor
    · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W);linarith
    · apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ W);linarith
  have b' : -2 < m-n ∧ m-n < 2 := by exact_mod_cast b
  rw [abs_le]
  rcases (show m-n=1 ∨ m-n= -1 ∨ m-n=0 by omega) with a|a|a <;>
    rw [a] at e <;>norm_num at e
  · rcases lt_abs.mp lo with g|g
    · exact ⟨le_abs.mpr (.inl (by linarith)),by constructor <;>linarith⟩
    exfalso;linarith
  · rcases lt_abs.mp lo with g|g
    · exfalso;linarith
    exact ⟨le_abs.mpr (.inr (by linarith)),by constructor <;>linarith⟩
  exact (bad (by linarith)).elim

private theorem close_labels (i : ℤ) :
    |lab (i+1+42)-lab (i+42)| ≤ 4 ∨ |lab (i+1+42)-lab (i+42)| = 86 := by
  rw [show i+1+42=i+42+1 by omega]
  by_cases cut : (i+42)%84=83
  · rw [(lab_cut cut).1,(lab_cut cut).2.1];norm_num
  left
  rcases lab_space cut with e|⟨a,b⟩
  · rw [abs_le];constructor <;>linarith
  rw [a,b];norm_num

private theorem near_anti {s t u : ℝ} (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (eq : |s-t|=Qval) (near : |t-u| ≤ 4) :
    41 ≤ rho (s-u) ∧ 0 ≤ s*(s-u) := by
  have lo : 41 ≤ |s-u| := by linarith [abs_sub_le s u t,abs_sub_comm t u]
  have hi : |s-u| ≤ 49 := by linarith [abs_sub_le s t u]
  rw [rho_eq_min (hs.1.dist hu.1),le_min_iff]
  refine ⟨⟨lo, by linarith⟩,?_⟩
  have bd := abs_le.mp ht.1.2
  rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at eq
  rw [abs_le] at near
  rcases hs.1.cases with h|h
  · apply mul_nonneg (by linarith);rcases eq with g|g <;>linarith
  apply mul_nonneg_of_nonpos_of_nonpos (by linarith);rcases eq with g|g <;>linarith

private theorem formal_pair_bound (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {j m : ℤ} {P : ℝ} (p : C.FoldCost (R.idx+1) (lab j) (R.x (lab (m+42))) P) :
    Qval - P < |B.Z j - R.firstTest m| ∧ Qval - P < |B.Z j - (R.firstTest m - R.row.size)| := by
  have e := B.formal_bound hexit (lab_mesh j) false p
  have f := B.formal_bound hexit (lab_mesh j) true p
  rw [Row.step_down, sub_neg_eq_add] at e
  rw [Row.step_up] at f
  rw [Z, RowMark.firstTest, Row.size,
    show R.x (lab (m+42)) + R.row.u - (R.row.u + R.row.v) = R.x (lab (m+42)) - R.row.v by ring]
  exact ⟨e, f⟩

private theorem guard_pair_with (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ) {D : ℝ} (hD : D ≤ 36)
    (g : |R.liftedTest (i+1) - R.liftedTest i| ≤ D)
    (cost : 54 ≤ |R.x (lab (i+42))-R.x (lab (i+1+42))| ∧
        |R.x (lab (i+42))-R.x (lab (i+1+42))| ≤ 85 →
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+42))) (Qval - D) ∧
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+42))) (Qval - D)) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  unfold Guard
  by_cases same : R.firstTest i-R.liftedTest i=R.firstTest (i+1)-R.liftedTest (i+1)
  · exact .inl same
  right
  by_cases low : |R.liftedTest (i+1)-R.liftedTest i| ≤ hFormal R.row.size
  · exact .inl ⟨(abs_le.mp low).2,.inl (abs_le.mp low).1⟩
  have price := gap_geom (W:=Hval+k R.row) (P:=R.leftLimit)
    (by linarith [show 0 ≤ k R.row from abs_nonneg _]) (by linarith)
    (by rw [show Hval+k R.row-90=k R.row by ring];exact R.test_rep i)
    (by rw [show Hval+k R.row-90=k R.row by ring];exact R.test_rep (i+1))
    (by linarith [hFormal_min R.row.size]) (g.trans hD) same
  rw [RowMark.firstTest,RowMark.firstTest,add_sub_add_right_eq_sub] at price
  obtain ⟨c,d⟩ := cost price
  obtain ⟨l,l'⟩ := B.formal_pair_bound hexit c
  obtain ⟨u,u'⟩ := B.formal_pair_bound hexit d
  have hh := hFormal_min R.row.size
  rw [abs_le] at g
  have bg := (B.Z_in j).bounds
  rcases le_total (R.liftedTest (i+1)) (R.liftedTest i) with h|h
  · left;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
    · intro e;rcases lt_abs.mp l' with p|p <;>linarith
    intro e;rcases lt_abs.mp u with p|p <;>linarith
  right;refine ⟨by linarith,.inr ⟨?_,?_⟩⟩
  · intro e;rcases lt_abs.mp u' with p|p <;>linarith
  intro e;rcases lt_abs.mp l with p|p <;>linarith

private theorem guard_pair35 (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ)
    (g : |R.liftedTest (i+1) - R.liftedTest i| ≤ 35)
    (cost : 54 ≤ |R.x (lab (i+42))-R.x (lab (i+1+42))| ∧
        |R.x (lab (i+42))-R.x (lab (i+1+42))| ≤ 85 →
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+42))) 10 ∧
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+42))) 10) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) :=
  B.guard_pair_with hexit hd i j (D := 35) (by norm_num) g
    (by rw [show Qval - 35 = 10 by norm_num [Qval]]; exact cost)

private theorem guard_pair36 (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ)
    (cost : 54 ≤ |R.x (lab (i+42))-R.x (lab (i+1+42))| ∧
        |R.x (lab (i+42))-R.x (lab (i+1+42))| ≤ 85 →
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+42))) 9 ∧
      C.FoldCost (R.idx+1) (lab j) (R.x (lab (i+1+42))) 9) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) :=
  B.guard_pair_with hexit hd i j (D := 36) le_rfl
    (by
      rw [RowMark.liftedTest, RowMark.liftedTest, add_sub_add_right_eq_sub,
        show i + 1 + 42 = i + 42 + 1 by omega]
      exact B.exit_steps hexit hd _)
    (by rw [show Qval - 36 = 9 by norm_num [Qval]]; exact cost)

private theorem guard_ordinary (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i j : ℤ) (h : i % 84 ≠ 83) (h41 : i % 84 ≠ 41) (eq : j = i ∨ j = i + 1) :
    Guard (B.Z j) (R.firstTest i) (R.firstTest (i+1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i+1)) := by
  have nearL := close_labels i
  have nearR := nearL
  rw [abs_sub_comm] at nearR
  have hstep : |R.liftedTest (i+1) - R.liftedTest i| ≤ 35 := by
    rw [RowMark.liftedTest, RowMark.liftedTest, add_sub_add_right_eq_sub,
      show i + 1 + 42 = i + 42 + 1 by omega]
    have hc : (i + 42) % 84 ≠ 83 := by omega
    have hsp : |lab (i + 42) - lab (i + 42 + 1)| ≤ 2 := by
      rcases lab_space hc with ⟨a, b⟩ | ⟨a, _⟩
      · rw [abs_le]; constructor <;> linarith
      · exfalso
        have h41' : (i + 42) % 84 ≠ 41 := by omega
        have hval : lab (i + 42) = Turn.g ((i + 42) % 84) := rfl
        have hmod : 0 ≤ (i + 42) % 84 ∧ (i + 42) % 84 < 84 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
        rw [hval, Turn.g] at a
        have a' : (i + 42) % 84 - 43 + 3 * ((i + 42) % 84 / 42) = -2 := by exact_mod_cast a
        omega
    exact (R.phase_inner (i + 42) hsp).trans (by linarith)
  apply B.guard_pair35 hexit hd i j hstep
  intro diff
  have z := lab_next h
  have l := near_anti (lab_mesh _) (lab_mesh _) (lab_mesh j) (lab_anti i)
    (by rw [abs_le]; rcases eq with m | m <;> rw [m] <;> constructor <;> linarith)
  have r := near_anti (lab_mesh _) (lab_mesh _) (lab_mesh j) (lab_anti (i+1))
    (by rw [abs_le]; rcases eq with m | m <;> rw [m] <;> constructor <;> linarith)
  refine ⟨R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _) l.1 l.2, ?_⟩
  rw [abs_sub_comm] at diff
  exact R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _) r.1 r.2

private theorem cut_fold_cost9 (R : C.RowMark) {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (hs2 : |s| = 2) (ht43 : |t| = 43) (hsame : 0 < s * t) (hA : C.A s ≤ 3.5) :
    C.FoldCost (R.idx + 1) t (R.x s) 9 ∨ 82 < |R.x s| := by
  let K := 2 + C.A s + C.f
  have hAb := C.A_bounds s
  have hK : K ≤ Qval := by unfold K; linarith [C.f_lt]
  have hown_eq : C.own s = C.own t ∧ C.A s = C.A t := by
    unfold own A
    rcases hs.1.cases with u | u <;> rcases ht.1.cases with v | v
    · simp only [ite_eq_left (show 0 < s by linarith), ite_eq_left (show 0 < t by linarith), and_self]
    · exfalso; linarith [mul_neg_of_pos_of_neg (show 0 < s by linarith) (show t < 0 by linarith)]
    · exfalso; linarith [mul_neg_of_neg_of_pos (show s < 0 by linarith) (show 0 < t by linarith)]
    · simp only [ite_eq_right (show ¬ 0 < s by linarith), ite_eq_right (show ¬ 0 < t by linarith), and_self]
  rcases C.fold_walk R.hi s (R.prefix_x hs).2 (K := K) hK with h | ⟨y, hy, hg⟩ | ⟨hg, _⟩
  · left
    refine ⟨C.own s C.n, K, h, ?_⟩
    rw [hown_eq.1, C.phi_eq_min, C.own_end ht.1, ht43, ← hown_eq.2, le_min_iff]
    unfold K
    constructor <;> linarith [C.f_add_r, C.f_lt]
  · left
    apply C.fold_cost_plain hy
    have hend := C.endpoint_alternative (by simpa using (R.prefix_x hs).append hy : Strip C.body (C.w + s) y)
    have hcen : |s + y| < C.r := by
      rcases hend with hc | ho
      · exact hc
      · exfalso
        rw [gap, abs_le] at hg
        unfold K at hg
        have hyb := hy.2.bounds
        rcases hs.1.cases with u | u
        · have hp : 0 < s := by linarith
          simp only [own, A, ite_eq_left hp] at hg hAb
          rw [abs_of_pos hp] at hs2
          rcases lt_abs.mp ho with a | a <;> linarith [C.f_lt]
        · have hn : s < 0 := by linarith
          simp only [own, A, ite_eq_right hn.not_gt] at hg hAb
          rw [abs_of_neg hn] at hs2
          rcases lt_abs.mp ho with a | a <;> linarith [C.f_lt]
    have hdiff : |t - s| = 41 := by
      rcases hs.1.cases with u | u <;> rcases ht.1.cases with v | v
      · rw [abs_of_pos (by linarith)] at hs2; rw [abs_of_pos (by linarith)] at ht43
        rw [abs_of_pos (by linarith)]; linarith
      · exfalso; linarith [mul_neg_of_pos_of_neg (show 0 < s by linarith) (show t < 0 by linarith)]
      · exfalso; linarith [mul_neg_of_neg_of_pos (show s < 0 by linarith) (show 0 < t by linarith)]
      · rw [abs_of_neg (by linarith)] at hs2; rw [abs_of_neg (by linarith)] at ht43
        rw [abs_of_neg (by linarith)]; linarith
    have hlip := abs_le.mp (abs_abs_sub_abs_le (t + y) (t - s))
    rw [show t + y - (t - s) = s + y by ring, hdiff] at hlip
    rw [C.phi_eq_min, le_min_iff]
    constructor <;> linarith [C.f_add_r, C.r_lt]
  · right
    rw [gap] at hg
    have hown : |C.own s (R.idx + 1)| ≤ Hval := (C.own s).mem (R.idx + 1) R.hi
    unfold K at hg
    linarith [abs_sub (R.x s) (C.own s (R.idx + 1)), C.f_lt, hAb.2]

private theorem guard_cut_side (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) (hc : i % 84 = 83)
    {s : ℝ} (hs : s = -2 ∨ s = 2)
    (cp : C.FoldCost (R.idx + 1) 43 (R.x s) (8 + C.f))
    (cn : C.FoldCost (R.idx + 1) (-43) (R.x s) (8 + C.f))
    (hqual : k R.row ≤ 15 ∨ (C.FoldCost (R.idx + 1) 43 (R.x s) 9 ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) 9) ∨
      C.A s ≤ 3.5 ∨
      (15 < tau R.row ∧ ∃ pos : Bool, s = small pos ∧ R.row.size < R.excGap pos ∧
        ∃ z y, C.Suffix (R.idx + 1) z y ∧ C.Outer (small (!pos)) y ∧
          |R.input (large pos) + R.row.step pos - z| ≤ R.row.size ∧ R.row.size < Nval - Qval)) :
    (s = -2 ∧ Guard (B.Z (i + 1)) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i + 1))) ∨
    (s = 2 ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i + 1))) := by
  obtain ⟨a, b, e, f⟩ := lab_cut hc
  have nearL := close_labels i
  have nearR := nearL
  rw [abs_sub_comm] at nearR
  have hsign : R.markSign = -1 := by have h := B.exit_neg; rw [hexit] at h; exact h
  have hLdiff : R.liftedTest (i + 1) - R.liftedTest i = R.V 2 - R.V (-2) := by
    rw [RowMark.liftedTest, RowMark.liftedTest, add_sub_add_right_eq_sub,
      show i + 1 + 42 = i + 42 + 1 by omega,
      RowMark.phase, RowMark.phase, RowMark.VPeriod, RowMark.VPeriod,
      period_next (by omega : (i + 42) % 84 ≠ 83), add_sub_add_right_eq_sub,
      show i + 42 + 1 = i + 1 + 42 by omega, e, f]
  have hstep36 : |R.liftedTest (i + 1) - R.liftedTest i| ≤ 36 := by
    rw [RowMark.liftedTest, RowMark.liftedTest, add_sub_add_right_eq_sub,
      show i + 1 + 42 = i + 42 + 1 by omega]
    exact B.exit_steps hexit hd _
  have hupper28 : R.liftedTest (i + 1) - R.liftedTest i ≤ 28 := by
    rw [hLdiff]; linarith [(R.jump_upper hsign).1]
  have h10_if_le35 (h35 : |R.liftedTest (i + 1) - R.liftedTest i| ≤ 35) :
      (s = -2 ∧ Guard (B.Z (i + 1)) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) ∨
      (s = 2 ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) := by
    rcases hs with rfl | rfl
    · refine .inl ⟨rfl, B.guard_pair35 hexit hd i (i + 1) h35 ?_⟩
      intro diff
      refine ⟨by rw [b, e]; exact C.fold_cost_weaken cn (by linarith [C.f_lt]), ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        (by rw [rho_eq_abs (lab_anti (i + 1)).le, lab_anti]; norm_num [Qval]) (by rw [f, b]; norm_num)
    · refine .inr ⟨rfl, B.guard_pair35 hexit hd i i h35 ?_⟩
      intro diff
      refine ⟨R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
        (by rw [rho_eq_abs (lab_anti i).le, lab_anti]; norm_num [Qval]) (by rw [e, a]; norm_num),
        by rw [a, f]; exact C.fold_cost_weaken cp (by linarith [C.f_lt])⟩
  rcases le_or_gt (-35) (R.liftedTest (i + 1) - R.liftedTest i) with hge | hlt
  · exact h10_if_le35 (abs_le.mpr ⟨hge, by linarith⟩)
  rcases hqual with hk15 | ⟨cp9, cn9⟩ | hA35 | ⟨h15, pos, hsp, hl, z, y, hy, ho, hg, hsize⟩
  · exact h10_if_le35 (by rw [hLdiff]; exact R.jump_zero.trans (by linarith [min_le_left (k R.row + 20) 58]))
  · rcases hs with rfl | rfl
    · refine .inl ⟨rfl, B.guard_pair36 hexit hd i (i + 1) ?_⟩
      intro diff
      refine ⟨by rw [b, e]; exact cn9, ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _) (by rw [f, b]; norm_num)
        (.inl (by rw [rho_eq_abs (lab_anti (i + 1)).le, lab_anti]; norm_num [Qval]))
    · refine .inr ⟨rfl, B.guard_pair36 hexit hd i i ?_⟩
      intro diff
      refine ⟨R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _) (by rw [e, a]; norm_num)
        (.inl (by rw [rho_eq_abs (lab_anti i).le, lab_anti]; norm_num [Qval])),
        by rw [a, f]; exact cp9⟩
  · rcases hs with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      unfold Guard
      by_cases same : R.firstTest i - R.liftedTest i = R.firstTest (i + 1) - R.liftedTest (i + 1)
      · exact .inl same
      right; left
      have price := gap_geom (W := Hval + k R.row) (P := R.leftLimit)
        (by linarith [R.k_nonneg]) (by linarith)
        (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep i)
        (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep (i + 1))
        (by linarith [abs_of_neg (by linarith : R.liftedTest (i + 1) - R.liftedTest i < 0)]) hstep36 same
      rw [RowMark.firstTest, RowMark.firstTest, add_sub_add_right_eq_sub] at price
      rw [abs_sub_comm] at price
      have cR := R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR price (lab_mesh (i + 1)) (by rw [f, b]; norm_num)
        (.inl (by rw [rho_eq_abs (lab_anti (i + 1)).le, lab_anti]; norm_num [Qval]))
      obtain ⟨u, _⟩ := B.formal_pair_bound hexit cR
      have hh := hFormal_min R.row.size
      have bg := (B.Z_in (i + 1)).bounds
      rw [abs_le] at hstep36
      refine ⟨by linarith, .inr ⟨?_, fun h' => by rcases lt_abs.mp u with p | p <;> linarith⟩⟩
      rcases cut_fold_cost9 R (small_mesh false) (large_mesh false) (by norm_num [small])
          (by norm_num [large, Qval]) (by norm_num [small, large, Qval]) (by simpa [small] using hA35) with cL | hbig
      · have cL' : C.FoldCost (R.idx + 1) (lab (i + 1)) (R.x (lab (i + 42))) 9 := by
          rw [b, e, show (-43 : ℝ) = large false by norm_num [large, Qval],
            show (-2 : ℝ) = small false by norm_num [small]]
          exact cL
        obtain ⟨_, l'⟩ := B.formal_pair_bound hexit cL'
        intro h'; rcases lt_abs.mp l' with p | p <;> linarith
      · intro h'
        have hbig' : 82 < |R.x (-2)| := by simpa [small] using hbig
        have hsub : R.firstTest i - R.row.size = R.x (-2) - R.row.v := by
          rw [RowMark.firstTest, e, Row.size]; ring
        have hsz : R.row.size ≤ 110 := by have := (abs_le.mp hd).2; unfold tau at this; linarith
        have hu := R.row.hu; have hv := R.row.hv
        unfold Row.size at hsz
        rw [hsub] at h'
        rcases lt_abs.mp hbig' with hx | hx <;> linarith
    · refine .inr ⟨rfl, ?_⟩
      unfold Guard
      by_cases same : R.firstTest i - R.liftedTest i = R.firstTest (i + 1) - R.liftedTest (i + 1)
      · exact .inl same
      right; left
      have price := gap_geom (W := Hval + k R.row) (P := R.leftLimit)
        (by linarith [R.k_nonneg]) (by linarith)
        (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep i)
        (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep (i + 1))
        (by linarith [abs_of_neg (by linarith : R.liftedTest (i + 1) - R.liftedTest i < 0)]) hstep36 same
      rw [RowMark.firstTest, RowMark.firstTest, add_sub_add_right_eq_sub] at price
      have cL := R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL price (lab_mesh i) (by rw [e, a]; norm_num)
        (.inl (by rw [rho_eq_abs (lab_anti i).le, lab_anti]; norm_num [Qval]))
      obtain ⟨_, l'⟩ := B.formal_pair_bound hexit cL
      have hh := hFormal_min R.row.size
      have bg := (B.Z_in i).bounds
      rw [abs_le] at hstep36
      refine ⟨by linarith, .inr ⟨fun h' => by rcases lt_abs.mp l' with p | p <;> linarith, ?_⟩⟩
      rcases cut_fold_cost9 R (small_mesh true) (large_mesh true) (by norm_num [small])
          (by norm_num [large, Qval]) (by norm_num [small, large, Qval]) (by simpa [small] using hA35) with cR | hbig
      · have cR' : C.FoldCost (R.idx + 1) (lab i) (R.x (lab (i + 1 + 42))) 9 := by
          rw [a, f, show (43 : ℝ) = large true by norm_num [large, Qval],
            show (2 : ℝ) = small true by norm_num [small]]
          exact cR
        obtain ⟨u, _⟩ := B.formal_pair_bound hexit cR'
        intro h'; rcases lt_abs.mp u with p | p <;> linarith
      · intro h'
        have hbig' : 82 < |R.x 2| := by simpa [small] using hbig
        have hft : R.firstTest (i + 1) = R.x 2 + R.row.u := by rw [RowMark.firstTest, f]
        have hsz : R.row.size ≤ 110 := by have := (abs_le.mp hd).2; unfold tau at this; linarith
        have hu := R.row.hu; have hv := R.row.hv
        unfold Row.size at hsz
        rw [hft] at h' ⊢
        rcases lt_abs.mp hbig' with hx | hx <;> linarith
  · have h18 : tau R.row ≤ 18 := B.exit_eighteen hexit
    have hwd : Hval + k R.row = R.row.size := by
      rw [k, abs_of_pos (by linarith : 0 < tau R.row)]; unfold tau; ring
    have hPeq : R.leftLimit = min (Hval - R.row.v) (max 0 (R.row.u - Hval)) := by
      rw [RowMark.leftLimit, projLo, ite_eq_left (by linarith : 0 ≤ tau R.row), sub_add_cancel]; rfl
    have hwrap_bounds (same : R.firstTest i - R.liftedTest i ≠ R.firstTest (i + 1) - R.liftedTest (i + 1)) :
        R.firstTest i ≤ R.leftLimit + 36 ∧ R.leftLimit + R.row.size - 36 ≤ R.firstTest (i + 1) := by
      obtain ⟨p0, q0, m0, hm0⟩ := R.test_rep i
      obtain ⟨p1, q1, m1, hm1⟩ := R.test_rep (i + 1)
      rw [hwd] at q0 q1 hm0 hm1
      have hdiff : R.firstTest i - R.firstTest (i + 1) + (R.liftedTest (i + 1) - R.liftedTest i) =
          ((m0 - m1 : ℤ) : ℝ) * R.row.size := by rw [Int.cast_sub, sub_mul]; linarith
      have hsz : 105 < R.row.size := by unfold tau at h15; linarith
      have h36' := abs_le.mp hstep36
      have hb1 : -2 < ((m0 - m1 : ℤ) : ℝ) := by
        apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ R.row.size); linarith
      have hb2 : ((m0 - m1 : ℤ) : ℝ) < 2 := by
        apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ R.row.size); linarith
      have hmi1 : -2 < m0 - m1 := by exact_mod_cast hb1
      have hmi2 : m0 - m1 < 2 := by exact_mod_cast hb2
      rcases (show m0 - m1 = 1 ∨ m0 - m1 = -1 ∨ m0 - m1 = 0 by omega) with h | h | h <;>
        rw [h] at hdiff <;> norm_num at hdiff
      · exfalso; linarith
      · exact ⟨by linarith, by linarith⟩
      · exact (same (by linarith)).elim
    cases pos
    · have hs_eq : s = -2 := by simpa [small] using hsp
      subst hs_eq
      by_cases hv11 : R.row.v < 11
      · have hle35 := R.exit_zero_le35_of_short_side hsign h15 h18
          (by rw [abs_sub_comm, ← hLdiff]; exact hstep36) false hl hy ho hg hsize hv11
        exfalso; linarith
      · refine .inl ⟨rfl, ?_⟩
        unfold Guard
        by_cases same : R.firstTest i - R.liftedTest i = R.firstTest (i + 1) - R.liftedTest (i + 1)
        · exact .inl same
        right; left
        have hwb := hwrap_bounds same
        have price := gap_geom (W := Hval + k R.row) (P := R.leftLimit)
          (by linarith [R.k_nonneg]) (by linarith)
          (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep i)
          (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep (i + 1))
          (by linarith [abs_of_neg (by linarith : R.liftedTest (i + 1) - R.liftedTest i < 0)]) hstep36 same
        rw [RowMark.firstTest, RowMark.firstTest, add_sub_add_right_eq_sub] at price
        rw [abs_sub_comm] at price
        have cR := R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR price (lab_mesh (i + 1)) (by rw [f, b]; norm_num)
          (.inl (by rw [rho_eq_abs (lab_anti (i + 1)).le, lab_anti]; norm_num [Qval]))
        obtain ⟨u, _⟩ := B.formal_pair_bound hexit cR
        have hh := hFormal_min R.row.size
        have bg := (B.Z_in (i + 1)).bounds
        rw [abs_le] at hstep36
        have hPW : R.leftLimit - R.row.size ≤ -101 := by
          have h1 : R.leftLimit ≤ max 0 (R.row.u - Hval) := hPeq ▸ min_le_right _ _
          unfold tau at h15; unfold Row.size at h15 ⊢
          rcases max_choice 0 (R.row.u - Hval) with hm | hm <;> rw [hm] at h1 <;> linarith
        refine ⟨by linarith, .inr ⟨fun h' => by linarith, fun h' => by rcases lt_abs.mp u with p | p <;> linarith⟩⟩
    · have hs_eq : s = 2 := by simpa [small] using hsp
      subst hs_eq
      by_cases hu11 : R.row.u < 11
      · have hle35 := R.exit_zero_le35_of_short_side hsign h15 h18
          (by rw [abs_sub_comm, ← hLdiff]; exact hstep36) true hl hy ho hg hsize hu11
        exfalso; linarith
      · refine .inr ⟨rfl, ?_⟩
        unfold Guard
        by_cases same : R.firstTest i - R.liftedTest i = R.firstTest (i + 1) - R.liftedTest (i + 1)
        · exact .inl same
        right; left
        have hwb := hwrap_bounds same
        have price := gap_geom (W := Hval + k R.row) (P := R.leftLimit)
          (by linarith [R.k_nonneg]) (by linarith)
          (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep i)
          (by rw [show Hval + k R.row - 90 = k R.row by ring]; exact R.test_rep (i + 1))
          (by linarith [abs_of_neg (by linarith : R.liftedTest (i + 1) - R.liftedTest i < 0)]) hstep36 same
        rw [RowMark.firstTest, RowMark.firstTest, add_sub_add_right_eq_sub] at price
        have cL := R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL price (lab_mesh i) (by rw [e, a]; norm_num)
          (.inl (by rw [rho_eq_abs (lab_anti i).le, lab_anti]; norm_num [Qval]))
        obtain ⟨_, l'⟩ := B.formal_pair_bound hexit cL
        have hh := hFormal_min R.row.size
        have bg := (B.Z_in i).bounds
        rw [abs_le] at hstep36
        have hPW : 101 ≤ R.leftLimit + R.row.size := by
          have h1 : min (Hval - R.row.v) (max 0 (R.row.u - Hval)) = R.leftLimit := hPeq.symm
          unfold tau at h15; unfold Row.size at h15 ⊢
          rcases min_choice (Hval - R.row.v) (max 0 (R.row.u - Hval)) with hm | hm <;> rw [hm] at h1
          · linarith
          · linarith [le_max_left (0 : ℝ) (R.row.u - Hval)]
        refine ⟨by linarith, .inr ⟨fun h' => by rcases lt_abs.mp l' with p | p <;> linarith, fun h' => by linarith⟩⟩

private theorem guard_zero_side (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) (h41 : i % 84 = 41)
    {y : ℝ} (hy : y = 43 ∨ y = -43)
    (hqual : k R.row ≤ 15 ∨ C.A y ≤ 3.5 ∨
      (15 < tau R.row ∧ ∃ pos : Bool, y = large pos ∧ R.row.size < R.excGap pos ∧
        ∃ z x, C.Suffix (R.idx + 1) z x ∧ C.Outer (small (!pos)) x ∧
          |R.input (large pos) + R.row.step pos - z| ≤ R.row.size ∧ R.row.size < Nval - Qval)) :
    (y = 43 ∧ Guard (B.Z (i + 1)) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i + 1))) ∨
    (y = -43 ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
      (R.liftedTest i) (R.liftedTest (i + 1))) := by
  have hi_m : lab i = -2 := by rw [lab, h41]; norm_num [Turn.g]
  have hi_p : lab (i + 1) = 2 := by
    have h42 : (i + 1) % 84 = 42 := by omega
    rw [lab, h42]; norm_num [Turn.g]
  have hcut42 : (i + 42) % 84 = 83 := by omega
  obtain ⟨ha42, hb42, _, _⟩ := lab_cut hcut42
  rw [show i + 42 + 1 = i + 1 + 42 by omega] at hb42
  have nearL := close_labels i
  have nearR := nearL
  rw [abs_sub_comm] at nearR
  have hsign : R.markSign = -1 := by have h := B.exit_neg; rw [hexit] at h; exact h
  have hLdiff : R.liftedTest (i + 1) - R.liftedTest i = R.V (-43) + R.markSign * W R.row - R.V 43 := by
    rw [RowMark.liftedTest, RowMark.liftedTest, add_sub_add_right_eq_sub,
      show i + 1 + 42 = i + 42 + 1 by omega,
      RowMark.phase, RowMark.phase, RowMark.VPeriod, RowMark.VPeriod,
      show i + 42 + 1 = i + 1 + 42 by omega, ha42, hb42,
      show i + 1 + 42 = i + 42 + 1 by omega, period_cut hcut42, Int.cast_add, Int.cast_one]
    ring
  have hupper28 : R.liftedTest (i + 1) - R.liftedTest i ≤ 28 := by
    rw [hLdiff]; linarith [(R.jump_upper hsign).2]
  have h10_if_le35 (h35 : |R.liftedTest (i + 1) - R.liftedTest i| ≤ 35) :
      (y = 43 ∧ Guard (B.Z (i + 1)) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) ∨
      (y = -43 ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) := by
    rcases hy with rfl | rfl
    · refine .inl ⟨rfl, B.guard_pair35 hexit hd i (i + 1) h35 ?_⟩
      intro diff
      refine ⟨R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
          (by rw [ha42, hi_p, rho_eq_abs (by norm_num [Hval])]; norm_num) (by rw [ha42, hi_p]; norm_num), ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        (by rw [hb42, hi_p, rho_eq_abs (by norm_num [Hval])]; norm_num) (by rw [hb42, hi_p]; norm_num)
    · refine .inr ⟨rfl, B.guard_pair35 hexit hd i i h35 ?_⟩
      intro diff
      refine ⟨R.neighbor_price (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
          (by rw [ha42, hi_m, rho_eq_abs (by norm_num [Hval])]; norm_num) (by rw [ha42, hi_m]; norm_num), ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        (by rw [hb42, hi_m, rho_eq_abs (by norm_num [Hval])]; norm_num) (by rw [hb42, hi_m]; norm_num)
  have h9_of_A (hA : C.A y ≤ 3.5) :
      (y = 43 ∧ Guard (B.Z (i + 1)) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) ∨
      (y = -43 ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i + 1)) R.row.size
        (R.liftedTest i) (R.liftedTest (i + 1))) := by
    rcases hy with rfl | rfl
    · refine .inl ⟨rfl, B.guard_pair36 hexit hd i (i + 1) ?_⟩
      intro diff
      refine ⟨R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
          (by rw [ha42, hi_p]; norm_num)
          (.inr (.inl ⟨by rw [ha42, hi_p, rho_eq_abs (by norm_num [Hval])]; norm_num, by rw [ha42]; exact hA⟩)), ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        (by rw [hb42, hi_p]; norm_num)
        (.inl (by rw [hb42, hi_p, rho_eq_abs (by norm_num [Hval])]; norm_num))
    · refine .inr ⟨rfl, B.guard_pair36 hexit hd i i ?_⟩
      intro diff
      refine ⟨R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
          (by rw [ha42, hi_m]; norm_num)
          (.inl (by rw [ha42, hi_m, rho_eq_abs (by norm_num [Hval])]; norm_num)), ?_⟩
      rw [abs_sub_comm] at diff
      exact R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
        (by rw [hb42, hi_m]; norm_num)
        (.inr (.inl ⟨by rw [hb42, hi_m, rho_eq_abs (by norm_num [Hval])]; norm_num, by rw [hb42]; exact hA⟩))
  rcases hqual with hk15 | hA35 | ⟨h15, pos, hyl, hl, z, x, hx, ho, hg, hsize⟩
  · exact h10_if_le35 (by rw [hLdiff]; exact R.jump_wrap.trans (by linarith [min_le_left (k R.row + 20) 58]))
  · exact h9_of_A hA35
  · by_cases hA : C.A y ≤ 3.5
    · exact h9_of_A hA
    · have hle := R.exit_wrap_le35_of_largeA hsign h15 (B.exit_eighteen hexit) pos hl
        (by rw [← hyl]; exact lt_of_not_ge hA) hx ho hg hsize
      rw [hsign, neg_one_mul] at hLdiff
      exact h10_if_le35 (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem common_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : B.BothTests R i := by
  by_cases h : i % 84 = 83
  · obtain ⟨a, b, e, f⟩ := lab_cut h
    obtain ⟨s, hs, cp, cn, hqual, g⟩ := B.turn_gap_cut hexit hd
    refine ⟨R.x s + R.row.u, ?_, B.as_pair (R := R) (s := s) (by rwa [a, b])⟩
    rcases B.guard_cut_side hexit hd i h hs cp cn hqual with ⟨h1, hg⟩ | ⟨h2, hg⟩
    · exact .inl ⟨by rw [RowMark.firstTest, e, h1], hg⟩
    · exact .inr ⟨by rw [RowMark.firstTest, f, h2], hg⟩
  by_cases h41 : i % 84 = 41
  · have hi_m : lab i = -2 := by rw [lab, h41]; norm_num [Turn.g]
    have hi_p : lab (i + 1) = 2 := by
      have h42 : (i + 1) % 84 = 42 := by omega
      rw [lab, h42]; norm_num [Turn.g]
    have hcut42 : (i + 42) % 84 = 83 := by omega
    obtain ⟨ha42, hb42, _, _⟩ := lab_cut hcut42
    rw [show i + 42 + 1 = i + 1 + 42 by omega] at hb42
    obtain ⟨y, hy, hqual, g⟩ := B.turn_gap_zero hexit hd
    refine ⟨R.x y + R.row.u, ?_, B.as_pair (R := R) (s := y) (by rwa [hi_m, hi_p])⟩
    rcases B.guard_zero_side hexit hd i h41 hy hqual with ⟨h1, hg⟩ | ⟨h2, hg⟩
    · exact .inl ⟨by rw [RowMark.firstTest, ha42, h1], hg⟩
    · exact .inr ⟨by rw [RowMark.firstTest, hb42, h2], hg⟩
  obtain ⟨s, hs, g⟩ := B.turn_gap_ordinary (B.divide_all hexit hd) hexit hd (lab_mesh i) (lab_mesh (i+1))
    (lab_mesh (i+42)) (lab_mesh (i+1+42)) ⟨Turn.g ((i+42) % 84), rfl⟩ ⟨Turn.g ((i+1+42) % 84), rfl⟩
    (lab_anti i) (lab_anti (i+1)) (lab_space h)
  refine ⟨R.x s + R.row.u, ?_, B.as_pair (R := R) (s := s) g⟩
  rcases hs with h₁ | h₂
  · exact .inl ⟨by rw [RowMark.firstTest, h₁], B.guard_ordinary hexit hd i (i + 1) h h41 (.inr rfl)⟩
  · exact .inr ⟨by rw [RowMark.firstTest, h₂], B.guard_ordinary hexit hd i i h h41 (.inl rfl)⟩

private theorem near_center {s t : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hs : Mesh s) (ht : Mesh t)
    (ha : |s-t|=Qval) (hsign : 0 ≤ s*(s-t))
    (near : tau R.row ≤ 9 ∨ |R.x s| ≤ Qval+4) (b : Bool) :
    34 < |(B.trackPath t).z-(R.x s-R.row.step b)| := by
  rcases near with h|h
  · have h_ctrl := R.controlled hs
    have hc := h_ctrl.control
    unfold Controlled at hc
    have he : |R.input s + (C.body[R.idx]'R.hi).step (projBit R.row (R.input s)) - R.x s| = 0 := by
      change |R.x s - R.x s| = 0; simp
    have hkap_le : |s| + C.A s - (9 + C.r) ≤ C.kappa C.U_main s := by
      rw [kappa, U_main, le_min_iff, le_min_iff]
      exact ⟨by linarith [C.f_lt, C.r_pos], by linarith [hs.1.2, (C.A_bounds s).2, C.f_lt, C.r_pos],
        by linarith [hs.1.2, (C.A_bounds s).2, C.f_lt, C.f_add_r]⟩
    have fee : C.FoldCost (R.idx + 1) t (R.x s) 11 :=
      C.fold_signed (M := 9 + C.r) (P := 11) (by norm_num) (by linarith [C.r_pos])
        R.hi hs.1 h_ctrl.path (projBit R.row (R.input s)) (R.legal hs)
        ⟨(abs_le.mp hd).1, by change tau R.row ≤ 44; linarith [abs_le.mp hd]⟩
        (by change R.row.size - Hval ≤ 9 at h; linarith) (by rw [he]; norm_num)
        (by rw [he]; linarith [C.r_pos]) (by split <;> exact le_rfl)
        (by rw [he]; linarith) (.inr rfl) ht.1 hsign
        (by rw [he, add_zero]; constructor <;> linarith [C.f_add_r])
    linarith [B.formal_bound hexit ht b fee]
  have recov : R.TurnRecovers s := by
    by_contra hn
    rcases hs.1.cases with m|m
    · linarith [(R.failed_pos hs (by linarith) hn).2.1,abs_le.mp h]
    linarith [(R.failed_neg hs (by linarith) hn).2.1,abs_le.mp h]
  obtain ⟨y,hy,co⟩ := recov
  have bu := C.main_budget hs.1
  have ac := C.accurate_end hs.1 (by simpa using (R.prefix_x hs).append hy) co bu.1 bu.2
  have fee : C.FoldCost (R.idx+1) t (R.x s) 11 := by
    apply C.fold_cost_plain hy
    have w : rho (s-t)=Qval := by rw [rho_eq_abs ha.le,ha]
    rcases ac with e|e
    · linarith [C.central_test (hs.1.dist ht.1) e]
    linarith [C.outer_test hs.1 (hs.1.dist ht.1) hsign e]
  linarith [B.formal_bound hexit ht b fee]

private theorem top_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : B.Z i+hFormal R.row.size < R.firstTest i-R.row.size)
    (e : R.firstTest i ≤ R.leftLimit+(Hval+k R.row)-37) : B.Z i < -51 := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have first : R.leftLimit + (Hval+k R.row) - R.row.size ≤ 20 := by
    have c := (R.test_bounds hd).2.2.2.1
    linarith
  have y : R.firstTest i-R.row.size = R.x (lab (i+42))-R.row.v := by
    rw [RowMark.firstTest,Row.size];ring
  by_contra! bad
  rw [y] at z
  have small : tau R.row ≤ 9 ∨ |R.x (lab (i+42))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 9
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have w : Hval+k R.row=R.row.size := by rw [k,abs_of_nonneg h];unfold tau;ring
    have p : 11 < R.leftLimit := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    have a := lt_of_lt_of_le p (min_le_right (Hval-R.row.v) (max 0 (R.row.u-Hval)))
    rw [lt_max_iff] at a
    right
    rw [abs_le]
    unfold tau Row.size at upper
    rcases a with a|a <;>constructor <;>linarith
  have f := B.near_center hexit hd (lab_mesh (i+42)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+42)).1 (lab_mesh i).1 (lab_anti i)).2 small true
  rw [Row.step_up] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith

private theorem bottom_margin (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ)
    (z : R.firstTest i+hFormal R.row.size < B.Z i)
    (e : R.leftLimit+37 ≤ R.firstTest i) : 51 < B.Z i := by
  have upper := B.exit_eighteen hexit
  have g := hFormal_min R.row.size
  have u := R.row.hu
  have v := R.row.hv
  have p0l := (abs_le.mp (R.test_bounds hd).2.2.1).1
  unfold RowMark.firstTest at z e
  by_contra! bad
  have small : tau R.row ≤ 9 ∨ |R.x (lab (i+42))| ≤ Qval+4 := by
    by_cases c : tau R.row ≤ 9
    · exact .inl c
    have h : 0 ≤ tau R.row := by linarith
    have p : R.leftLimit < -11 := by linarith
    rw [RowMark.leftLimit,projLo,ite_eq_left h,sub_add_cancel] at p
    rcases min_lt_iff.mp p with a|a
    · right
      rw [abs_le]
      unfold tau Row.size at upper
      constructor <;>linarith
    linarith [le_max_left (0:ℝ) (R.row.u-Hval)]
  have f := B.near_center hexit hd (lab_mesh (i+42)) (lab_mesh i) (lab_anti i)
    (fold_antipodes (lab_mesh (i+42)).1 (lab_mesh i).1 (lab_anti i)).2 small false
  rw [Row.step_down,sub_neg_eq_add] at f
  change 34 < |B.Z i - _| at f
  rcases lt_abs.mp f with m|m <;>linarith

private theorem first_far (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) : OwnFar (B.Z i) (R.firstTest i) R.row.size R.leftLimit (k R.row) := by
  have hdir : 0 ≤ lab (i+42) * (lab (i+42) - lab i) := by
    apply opposite_direction
    have a := abs_le.mp (lab_mesh i).1.2
    rcases lab_pair i with ⟨h,e⟩ | ⟨h,e⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le
  have hr : Qval ≤ rho (lab (i+42) - lab i) := by
    rw [rho_eq_abs (lab_anti i).le, lab_anti]
  have h := B.turn_gap hexit hd (lab_mesh (i+42)) (lab_mesh i) hr hdir
  refine ⟨?_,B.top_margin hexit hd i,B.bottom_margin hexit hd i⟩
  rw [Far, RowMark.firstTest, Row.size,
    show R.x (lab (i+42)) + R.row.u - (R.row.u + R.row.v) =
      R.x (lab (i+42)) - R.row.v by ring]
  have a := h false
  rw [Row.step_down, sub_neg_eq_add] at a
  exact ⟨a, h true⟩

private theorem spike_bridge (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (S : B.SheetSpike) :
    Turn.J (B.Z (S.mid + 1)) (R.firstTest (S.mid + 1)) (R.liftedTest (S.mid + 1)) (k R.row) R.row.size -
      2 * B.Kt (S.mid + 1) =
    Turn.J (B.Z (S.mid - 1)) (R.firstTest (S.mid - 1)) (R.liftedTest (S.mid - 1)) (k R.row) R.row.size -
      2 * B.Kt (S.mid - 1) := by
  have htau : tau R.row ≤ 8 := by
    by_contra! hgt
    exact B.ent_not_wrapped_of_wide hexit (by unfold tau at hgt; linarith) S.pos
      (by rw [S.he]; exact S.hw)
  have hrange : S.start ≤ S.mid - 1 ∧ S.mid + 1 ≤ S.start + 42 := by
    have hst := S.hstart; have hmi := S.hmid
    cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hst hmi <;> omega
  have hcut1 : (S.mid - 1) % 84 ≠ 83 := S.no_cut (S.mid - 1) hrange.1 (by omega)
  have hcut2 : S.mid % 84 ≠ 83 := S.no_cut S.mid (by omega) (by omega)
  have hmods : (S.pos = false ∧ S.mid % 84 = 41 ∧ (S.mid - 1) % 84 = 40 ∧
      lab (S.mid + 42) = 43 ∧ lab (S.mid + 1 + 42) = -43 ∧
      lab (S.mid - 1) = -3 ∧ lab (S.mid + 1) = 2) ∨
      (S.pos = true ∧ (S.mid - 1) % 84 = 41 ∧ S.mid % 84 = 42 ∧
      lab (S.mid + 42) = -43 ∧ lab (S.mid - 1 + 42) = 43 ∧
      lab (S.mid - 1) = -2 ∧ lab (S.mid + 1) = 3) := by
    have hi0 := S.hi₀; have hmi := S.hmid
    cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hi0 hmi
    · left
      have h0 : S.mid % 84 = 41 := by omega
      have h1 : (S.mid - 1) % 84 = 40 := by omega
      have h2 : (S.mid + 42) % 84 = 83 := by omega
      have h3 : (S.mid + 1 + 42) % 84 = 0 := by omega
      have h4 : (S.mid + 1) % 84 = 42 := by omega
      exact ⟨rfl, h0, h1, by norm_num [lab, g, h2], by norm_num [lab, g, h3],
        by norm_num [lab, g, h1], by norm_num [lab, g, h4]⟩
    · right
      have h0 : (S.mid - 1) % 84 = 41 := by omega
      have h1 : S.mid % 84 = 42 := by omega
      have h2 : (S.mid + 42) % 84 = 0 := by omega
      have h3 : (S.mid - 1 + 42) % 84 = 83 := by omega
      have h4 : (S.mid + 1) % 84 = 43 := by omega
      exact ⟨rfl, h0, h1, by norm_num [lab, g, h2], by norm_num [lab, g, h3],
        by norm_num [lab, g, h0], by norm_num [lab, g, h4]⟩
  by_cases hstd : k R.row ≤ 15 ∨ C.A (lab (S.mid + 42)) ≤ 3.5
  · have hs43 : |lab (S.mid + 42)| = 43 := by
      rcases hmods with ⟨_, _, _, a, _, _, _⟩ | ⟨_, _, _, a, _, _, _⟩ <;> rw [a] <;> norm_num
    have hd1 : 41 ≤ |lab (S.mid + 42) - lab (S.mid - 1)| ∧
        |lab (S.mid + 42) - lab (S.mid - 1)| ≤ 46 := by
      rcases hmods with ⟨_, _, _, a, _, b, _⟩ | ⟨_, _, _, a, _, b, _⟩ <;> rw [a, b] <;> norm_num
    have hd2 : 41 ≤ |lab (S.mid + 42) - lab (S.mid + 1)| ∧
        |lab (S.mid + 42) - lab (S.mid + 1)| ≤ 46 := by
      rcases hmods with ⟨_, _, _, a, _, _, c⟩ | ⟨_, _, _, a, _, _, c⟩ <;> rw [a, c] <;> norm_num
    have hdir1 : 0 ≤ lab (S.mid + 42) * (lab (S.mid + 42) - lab (S.mid - 1)) := by
      rcases hmods with ⟨_, _, _, a, _, b, _⟩ | ⟨_, _, _, a, _, b, _⟩ <;> rw [a, b] <;> norm_num
    have hdir2 : 0 ≤ lab (S.mid + 42) * (lab (S.mid + 42) - lab (S.mid + 1)) := by
      rcases hmods with ⟨_, _, _, a, _, _, c⟩ | ⟨_, _, _, a, _, _, c⟩ <;> rw [a, c] <;> norm_num
    have hbr := B.bridge_spike_tests hexit hd htau (lab_mesh (S.mid + 42))
      (lab_mesh (S.mid - 1)) (lab_mesh (S.mid + 1)) hs43 hd1 hd2 hdir1 hdir2
    have hstep_b (b : Bool) :
        hFormal R.row.size < |B.Z (S.mid - 1) - (R.x (lab (S.mid + 42)) - R.row.step b)| ∧
        hFormal R.row.size < |B.Z (S.mid + 1) - (R.x (lab (S.mid + 42)) - R.row.step b)| ∧
        I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 42)) - R.row.step b) -
          I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 42)) - R.row.step b) =
        B.Kt (S.mid + 1) - B.Kt (S.mid - 1) := by
      obtain ⟨f1, f2, y, P, Q, hP, hQ, _, g1, g2, heq⟩ := hbr b
      refine ⟨f1, f2, heq.trans ?_⟩
      exact B.turn_close_pair (by linarith [S.X_bridge]) g1 g2 hP hQ
    obtain ⟨f1_lo, f2_lo, hI_lo⟩ := hstep_b false
    obtain ⟨f1_hi, f2_hi, hI_hi⟩ := hstep_b true
    rw [Row.step_down, sub_neg_eq_add] at f1_lo f2_lo hI_lo
    rw [Row.step_up] at f1_hi f2_hi hI_hi
    have hsub : R.firstTest S.mid - R.row.size = R.x (lab (S.mid + 42)) - R.row.v := by
      rw [RowMark.firstTest, Row.size]; ring
    have hfar1 : Far (B.Z (S.mid - 1)) (R.firstTest S.mid) R.row.size := ⟨f1_lo, by rw [hsub]; exact f1_hi⟩
    have hfar2 : Far (B.Z (S.mid + 1)) (R.firstTest S.mid) R.row.size := ⟨f2_lo, by rw [hsub]; exact f2_hi⟩
    have hguards : Guard (B.Z (S.mid - 1)) (R.firstTest (S.mid - 1)) (R.firstTest S.mid) R.row.size
        (R.liftedTest (S.mid - 1)) (R.liftedTest S.mid) ∧
        Guard (B.Z (S.mid + 1)) (R.firstTest S.mid) (R.firstTest (S.mid + 1)) R.row.size
        (R.liftedTest S.mid) (R.liftedTest (S.mid + 1)) := by
      rcases hmods with ⟨_, h41, h40, ha, _, _, _⟩ | ⟨_, h41, h42, ha, _, _, _⟩
      · refine ⟨?_, ?_⟩
        · have hg1 := B.guard_ordinary hexit hd (S.mid - 1) (S.mid - 1) hcut1 (by omega) (.inl rfl)
          rwa [show S.mid - 1 + 1 = S.mid by omega] at hg1
        · rcases B.guard_zero_side hexit hd S.mid h41 (y := 43) (.inl rfl)
            (hstd.imp_right (fun hA => .inl (by rwa [← ha]))) with ⟨_, hg⟩ | ⟨hbad, _⟩
          · exact hg
          · norm_num at hbad
      · refine ⟨?_, ?_⟩
        · rcases B.guard_zero_side hexit hd (S.mid - 1) h41 (y := -43) (.inr rfl)
            (hstd.imp_right (fun hA => .inl (by rwa [← ha]))) with ⟨hbad, _⟩ | ⟨_, hg⟩
          · norm_num at hbad
          · rwa [show S.mid - 1 + 1 = S.mid by omega] at hg
        · exact B.guard_ordinary hexit hd S.mid (S.mid + 1) hcut2 (by omega) (.inr rfl)
    have hJ1 := Turn.J_eq (R.test_bounds hd) (R.test_rep (S.mid - 1)) (R.test_rep S.mid)
      (B.Z_in (S.mid - 1)) (B.first_far hexit hd (S.mid - 1)).ordinary hfar1
      (by have := R.test_step B hexit hd (S.mid - 1); rw [show S.mid - 1 + 1 = S.mid by omega] at this; exact this) hguards.1
    have hJ2 := Turn.J_eq (R.test_bounds hd) (R.test_rep S.mid) (R.test_rep (S.mid + 1))
      (B.Z_in (S.mid + 1)) hfar2 (B.first_far hexit hd (S.mid + 1)).ordinary
      (R.test_step B hexit hd S.mid) hguards.2
    rw [hJ2, ← hJ1]
    unfold Turn.J Turn.cnt
    rw [hsub]
    change (I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 42)) + R.row.u) +
        I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid + 1) =
      (I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 42)) + R.row.u) +
        I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid - 1)
    linarith only [hI_lo, hI_hi]
  · push Not at hstd
    obtain ⟨hk15, hA35⟩ := hstd
    have hneg : tau R.row < 0 := by
      unfold k at hk15
      rcases lt_abs.mp hk15 with h | h <;> linarith
    have htot : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2 * C.f := C.total_deficit
    have hfar_of_46 {m j : ℤ} (hm46 : |lab (m + 42) - lab j| = 46)
        (hdir : 0 ≤ lab (m + 42) * (lab (m + 42) - lab j)) :
        Far (B.Z j) (R.firstTest m) R.row.size := by
      have hcost := R.fold_true_cost hd (by linarith) (lab_mesh (m + 42)) (lab_mesh j)
        (by rw [rho_eq_min ((lab_mesh _).1.dist (lab_mesh _).1), hm46, le_min_iff]; constructor <;> norm_num [Qval, Hval])
        (.inr (by linarith)) hdir
      have hlo := B.formal_bound hexit (lab_mesh j) false hcost
      have hhi := B.formal_bound hexit (lab_mesh j) true hcost
      rw [Row.step_down, sub_neg_eq_add] at hlo
      rw [Row.step_up] at hhi
      have hsub : R.firstTest m - R.row.size = R.x (lab (m + 42)) - R.row.v := by
        rw [RowMark.firstTest, Row.size]; ring
      rw [Far, Z, hsub, RowMark.firstTest]
      exact ⟨by linarith, by linarith⟩
    rcases hmods with ⟨_, h41, h40, ha43, hb43, hlm3, hlp2⟩ | ⟨_, h41, h42, ha43, hb43, hlm2, hlp3⟩
    · have hAm43 : C.A (-43) ≤ 0.5 := by
        rw [ha43] at hA35; norm_num [A] at hA35 ⊢; linarith [C.f_lt]
      have hbr := B.bridge_spike_tests_neg hexit hd hneg (lab_mesh (S.mid + 1 + 42))
        (lab_mesh (S.mid - 1)) (lab_mesh (S.mid + 1))
        (by rw [hb43, hlm3]; norm_num) (by rw [hb43, hlp2]; norm_num)
        (by rw [hb43, hlm3]; norm_num) (by rw [hb43, hlp2]; norm_num)
      have hstep_b (b : Bool) :
          hFormal R.row.size < |B.Z (S.mid - 1) - (R.x (lab (S.mid + 1 + 42)) - R.row.step b)| ∧
          hFormal R.row.size < |B.Z (S.mid + 1) - (R.x (lab (S.mid + 1 + 42)) - R.row.step b)| ∧
          I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 1 + 42)) - R.row.step b) -
            I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 1 + 42)) - R.row.step b) =
          B.Kt (S.mid + 1) - B.Kt (S.mid - 1) := by
        obtain ⟨f1, f2, y, P, Q, hP, hQ, _, g1, g2, heq⟩ := hbr b
        refine ⟨f1, f2, heq.trans ?_⟩
        exact B.turn_close_pair (by linarith [S.X_bridge]) g1 g2 hP hQ
      obtain ⟨f1_lo, _, hI_lo⟩ := hstep_b false
      obtain ⟨f1_hi, _, hI_hi⟩ := hstep_b true
      rw [Row.step_down, sub_neg_eq_add] at f1_lo hI_lo
      rw [Row.step_up] at f1_hi hI_hi
      have hsub : R.firstTest (S.mid + 1) - R.row.size = R.x (lab (S.mid + 1 + 42)) - R.row.v := by
        rw [RowMark.firstTest, Row.size]; ring
      have hfar_end : Far (B.Z (S.mid - 1)) (R.firstTest (S.mid + 1)) R.row.size :=
        ⟨f1_lo, by rw [hsub]; exact f1_hi⟩
      have hfar_mid : Far (B.Z (S.mid - 1)) (R.firstTest S.mid) R.row.size :=
        hfar_of_46 (by rw [ha43, hlm3]; norm_num) (by rw [ha43, hlm3]; norm_num)
      have hg1 := B.guard_ordinary hexit hd (S.mid - 1) (S.mid - 1) hcut1 (by omega) (.inl rfl)
      rw [show S.mid - 1 + 1 = S.mid by omega] at hg1
      have nearL := close_labels S.mid
      have nearR := nearL; rw [abs_sub_comm] at nearR
      have hg2 : Guard (B.Z (S.mid - 1)) (R.firstTest S.mid) (R.firstTest (S.mid + 1)) R.row.size
          (R.liftedTest S.mid) (R.liftedTest (S.mid + 1)) := by
        apply B.guard_pair36 hexit hd S.mid (S.mid - 1)
        intro diff
        refine ⟨R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
            (by rw [ha43, hlm3]; norm_num)
            (.inl (by rw [ha43, hlm3, rho_eq_min (by norm_num [Hval])]; norm_num [Hval])), ?_⟩
        rw [abs_sub_comm] at diff
        exact R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
          (by rw [hb43, hlm3]; norm_num)
          (.inr (.inr ⟨by rw [hb43, hlm3, rho_eq_abs (by norm_num [Hval])]; norm_num, by rw [hb43]; exact hAm43⟩))
      have hJ1 := Turn.J_eq (R.test_bounds hd) (R.test_rep (S.mid - 1)) (R.test_rep S.mid)
        (B.Z_in (S.mid - 1)) (B.first_far hexit hd (S.mid - 1)).ordinary hfar_mid
        (by have := R.test_step B hexit hd (S.mid - 1); rw [show S.mid - 1 + 1 = S.mid by omega] at this; exact this) hg1
      have hJ2 := Turn.J_eq (R.test_bounds hd) (R.test_rep S.mid) (R.test_rep (S.mid + 1))
        (B.Z_in (S.mid - 1)) hfar_mid hfar_end (R.test_step B hexit hd S.mid) hg2
      rw [← hJ1, ← hJ2]
      unfold Turn.J Turn.cnt
      rw [hsub]
      change (I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 1 + 42)) + R.row.u) +
          I (B.Z (S.mid + 1)) (R.x (lab (S.mid + 1 + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid + 1) =
        (I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 1 + 42)) + R.row.u) +
          I (B.Z (S.mid - 1)) (R.x (lab (S.mid + 1 + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid - 1)
      linarith only [hI_lo, hI_hi]
    · have hA43 : C.A 43 ≤ 0.5 := by
        rw [ha43] at hA35; norm_num [A] at hA35 ⊢; linarith [C.f_lt]
      have hbr := B.bridge_spike_tests_neg hexit hd hneg (lab_mesh (S.mid - 1 + 42))
        (lab_mesh (S.mid - 1)) (lab_mesh (S.mid + 1))
        (by rw [hb43, hlm2]; norm_num) (by rw [hb43, hlp3]; norm_num)
        (by rw [hb43, hlm2]; norm_num) (by rw [hb43, hlp3]; norm_num)
      have hstep_b (b : Bool) :
          hFormal R.row.size < |B.Z (S.mid - 1) - (R.x (lab (S.mid - 1 + 42)) - R.row.step b)| ∧
          hFormal R.row.size < |B.Z (S.mid + 1) - (R.x (lab (S.mid - 1 + 42)) - R.row.step b)| ∧
          I (B.Z (S.mid + 1)) (R.x (lab (S.mid - 1 + 42)) - R.row.step b) -
            I (B.Z (S.mid - 1)) (R.x (lab (S.mid - 1 + 42)) - R.row.step b) =
          B.Kt (S.mid + 1) - B.Kt (S.mid - 1) := by
        obtain ⟨f1, f2, y, P, Q, hP, hQ, _, g1, g2, heq⟩ := hbr b
        refine ⟨f1, f2, heq.trans ?_⟩
        exact B.turn_close_pair (by linarith [S.X_bridge]) g1 g2 hP hQ
      obtain ⟨_, f2_lo, hI_lo⟩ := hstep_b false
      obtain ⟨_, f2_hi, hI_hi⟩ := hstep_b true
      rw [Row.step_down, sub_neg_eq_add] at f2_lo hI_lo
      rw [Row.step_up] at f2_hi hI_hi
      have hsub : R.firstTest (S.mid - 1) - R.row.size = R.x (lab (S.mid - 1 + 42)) - R.row.v := by
        rw [RowMark.firstTest, Row.size]; ring
      have hfar_end : Far (B.Z (S.mid + 1)) (R.firstTest (S.mid - 1)) R.row.size :=
        ⟨f2_lo, by rw [hsub]; exact f2_hi⟩
      have hfar_mid : Far (B.Z (S.mid + 1)) (R.firstTest S.mid) R.row.size :=
        hfar_of_46 (by rw [ha43, hlp3]; norm_num) (by rw [ha43, hlp3]; norm_num)
      have hg2 := B.guard_ordinary hexit hd S.mid (S.mid + 1) hcut2 (by omega) (.inr rfl)
      have nearL := close_labels (S.mid - 1)
      have nearR := nearL; rw [abs_sub_comm] at nearR
      have hg1 : Guard (B.Z (S.mid + 1)) (R.firstTest (S.mid - 1)) (R.firstTest S.mid) R.row.size
          (R.liftedTest (S.mid - 1)) (R.liftedTest S.mid) := by
        have h := B.guard_pair36 hexit hd (S.mid - 1) (S.mid + 1) (by
          intro diff
          have he1 : S.mid - 1 + 1 + 42 = S.mid + 42 := by omega
          refine ⟨R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearL diff (lab_mesh _)
              (by rw [hb43, hlp3]; norm_num)
              (.inr (.inr ⟨by rw [hb43, hlp3, rho_eq_abs (by norm_num [Hval])]; norm_num, by rw [hb43]; exact hA43⟩)), ?_⟩
          rw [abs_sub_comm] at diff
          exact R.neighbor_price9 (lab_mesh _) (lab_mesh _) nearR diff (lab_mesh _)
            (by rw [he1, ha43, hlp3]; norm_num)
            (.inl (by rw [he1, ha43, hlp3, rho_eq_min (by norm_num [Hval])]; norm_num [Hval])))
        rwa [show S.mid - 1 + 1 = S.mid by omega] at h
      have hJ2 := Turn.J_eq (R.test_bounds hd) (R.test_rep S.mid) (R.test_rep (S.mid + 1))
        (B.Z_in (S.mid + 1)) hfar_mid (B.first_far hexit hd (S.mid + 1)).ordinary
        (R.test_step B hexit hd S.mid) hg2
      have hJ1 := Turn.J_eq (R.test_bounds hd) (R.test_rep (S.mid - 1)) (R.test_rep S.mid)
        (B.Z_in (S.mid + 1)) hfar_end hfar_mid
        (by have := R.test_step B hexit hd (S.mid - 1); rw [show S.mid - 1 + 1 = S.mid by omega] at this; exact this) hg1
      rw [hJ2, hJ1]
      unfold Turn.J Turn.cnt
      rw [hsub]
      change (I (B.Z (S.mid + 1)) (R.x (lab (S.mid - 1 + 42)) + R.row.u) +
          I (B.Z (S.mid + 1)) (R.x (lab (S.mid - 1 + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid + 1) =
        (I (B.Z (S.mid - 1)) (R.x (lab (S.mid - 1 + 42)) + R.row.u) +
          I (B.Z (S.mid - 1)) (R.x (lab (S.mid - 1 + 42)) - R.row.v) + _) - 2 * B.Kt (S.mid - 1)
      linarith only [hI_lo, hI_hi]

theorem exclude_row (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) : False :=
  B.exclude_row_given_tests hexit hd (B.first_far hexit hd) (B.common_pair hexit hd)
    (B.spike_bridge hexit hd)

end C95.TwoRefContext.BlockContext
