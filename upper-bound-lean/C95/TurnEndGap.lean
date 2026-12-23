module

public import C95.TurnSuffix

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn

variable {C : TwoRefContext} (B : C.BlockContext)
variable {t s : ℝ}

def endExcess (t : ℝ) := sgn t * (t + (B.trackPath t).z) - Hval

theorem end_suffix (hf : B.exitMark = .final) (ht : Mesh t) :
    C.Suffix B.exitVertex (B.trackPath t).z (B.trackPath t).z := by
  have e : B.exitVertex = C.n := by rw [exitVertex, hf]; rfl
  rw [Suffix, e, n, List.drop_length]
  exact Run.nil ((B.track_spec ht).1 _ le_rfl)

theorem end_branch (hf : B.exitMark = .final) (ht : Mesh t) :
    |t + (B.trackPath t).z| < 2 ∨ -2 < B.endExcess t := by
  have e : B.exitVertex = C.n := by rw [exitVertex, hf]; rfl
  have p := B.track_end_prefix ht
  rw [Prefix, e, n, List.take_length] at p
  rcases C.endpoint_alternative p with a | a
  · exact .inl (a.trans C.r_lt)
  right
  have z := p.2.bounds
  unfold endExcess
  rcases ht.1.cases with b | b
  · have b' : 0 < t := by linarith
    rw [sgn, ite_eq_left b', one_mul]
    rcases lt_abs.mp a with d | d <;> linarith [C.f_lt]
  · have b' : t < 0 := by linarith
    rw [sgn, ite_eq_right b'.not_gt, ite_eq_left b', neg_one_mul]
    rcases lt_abs.mp a with d | d <;> linarith [C.f_lt]

private theorem near_rho (ht : Mesh t) (hs : Mesh s) (hd : |(|t-s| - Qval)| ≤ 4) :
    Qval - 4 ≤ rho (t-s) := by
  rw [rho_eq_min (ht.1.dist hs.1), le_min_iff]
  constructor <;> linarith [abs_le.mp hd]

theorem end_central_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hd : |(|t-s| - Qval)| ≤ 4) (hc : |t + (B.trackPath t).z| < 2)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 8 < |B.trackPath t j - B.trackPath s j| := by
  have h := B.suffix_gap hs ht (B.end_suffix hf ht) j hj
  rw [abs_sub_comm (B.trackPath s j)] at h
  linarith only [h, C.central_test (ht.1.dist hs.1) hc.le, near_rho ht hs hd]

theorem end_excess_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 4)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 6 - |B.endExcess t| < |B.trackPath t j - B.trackPath s j| := by
  have h := B.suffix_gap hs ht (B.end_suffix hf ht) j hj
  rw [abs_sub_comm (B.trackPath s j)] at h
  have a := C.outer_test ht.1 (ht.1.dist hs.1) (opposite_direction hopp.le)
    (y := (B.trackPath t).z) (b := |B.endExcess t|) le_rfl
  unfold endExcess at *
  linarith only [h, a, near_rho ht hs hd]

theorem end_excess_sum (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 4) :
    B.endExcess t + B.endExcess s < 10 + |B.endExcess t| := by
  have u := B.forward_upper ht hs (by linarith [abs_nonneg (B.endExcess t)] :
    Qval - 6 - |B.endExcess t| ≤ Qval) (B.end_excess_gap hf ht hs hopp hd)
    B.blockRows.length le_rfl
  change |(B.trackPath t).z - (B.trackPath s).z| < _ at u
  have a := abs_lt.mp u
  have d := abs_le.mp hd
  unfold endExcess at *
  rcases mul_neg_iff.mp hopp with ⟨p,q⟩ | ⟨p,q⟩
  · rw [sgn, ite_eq_left p, sgn, ite_eq_right q.not_gt, ite_eq_left q, one_mul, neg_one_mul] at *
    linarith only [a, d, le_abs_self (t-s)]
  · rw [sgn, ite_eq_right p.not_gt, ite_eq_left p, sgn, ite_eq_left q, neg_one_mul, one_mul] at *
    linarith only [a, d, neg_le_abs (t-s)]

theorem end_excess_lt (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 4) (hs' : -2 < B.endExcess s) :
    B.endExcess t < 14 := by
  have a := B.end_excess_sum hf hs ht (by rwa [mul_comm]) (by rwa [abs_sub_comm s t])
  rcases le_total 0 (B.endExcess s) with z | z
  · rw [abs_of_nonneg z] at a
    linarith
  · rw [abs_of_nonpos z] at a
    linarith

theorem end_near_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 4)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 16 < |B.trackPath t j - B.trackPath s j| := by
  have hd' : |(|s-t| - Qval)| ≤ 4 := by rwa [abs_sub_comm s t]
  rcases B.end_branch hf ht with a | a
  · linarith [B.end_central_gap hf ht hs hd a j hj]
  rcases B.end_branch hf hs with b | b
  · rw [abs_sub_comm]
    linarith [B.end_central_gap hf hs ht hd' b j hj]
  rcases le_total (B.endExcess t) 0 with z | z
  · have g := B.end_excess_gap hf ht hs hopp hd j hj
    rw [abs_of_nonpos z] at g
    linarith
  · have u := B.end_excess_sum hf ht hs hopp hd
    rw [abs_of_nonneg z] at u
    have c : |B.endExcess s| < 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_sub_comm]
    linarith [B.end_excess_gap hf hs ht (by rwa [mul_comm]) hd' j hj]

private theorem exact_rho (ht : Mesh t) (hs : Mesh s) (hd : |(|t-s| - Qval)| ≤ 0) :
    Qval - 0 ≤ rho (t-s) := by
  rw [rho_eq_min (ht.1.dist hs.1), le_min_iff]
  constructor <;> linarith [abs_le.mp hd]

theorem exact_central_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hd : |(|t-s| - Qval)| ≤ 0) (hc : |t + (B.trackPath t).z| < 2)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 4 < |B.trackPath t j - B.trackPath s j| := by
  have h := B.suffix_gap hs ht (B.end_suffix hf ht) j hj
  rw [abs_sub_comm (B.trackPath s j)] at h
  linarith only [h, C.central_test (ht.1.dist hs.1) hc.le, exact_rho ht hs hd]

theorem exact_excess_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 0)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 2 - |B.endExcess t| < |B.trackPath t j - B.trackPath s j| := by
  have h := B.suffix_gap hs ht (B.end_suffix hf ht) j hj
  rw [abs_sub_comm (B.trackPath s j)] at h
  have a := C.outer_test ht.1 (ht.1.dist hs.1) (opposite_direction hopp.le)
    (y := (B.trackPath t).z) (b := |B.endExcess t|) le_rfl
  unfold endExcess at *
  linarith only [h, a, exact_rho ht hs hd]

theorem exact_excess_sum (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 0) :
    B.endExcess t + B.endExcess s < 2 + |B.endExcess t| := by
  have u := B.forward_upper ht hs (by linarith [abs_nonneg (B.endExcess t)] :
    Qval - 2 - |B.endExcess t| ≤ Qval) (B.exact_excess_gap hf ht hs hopp hd)
    B.blockRows.length le_rfl
  change |(B.trackPath t).z - (B.trackPath s).z| < _ at u
  have a := abs_lt.mp u
  have d := abs_le.mp hd
  unfold endExcess at *
  rcases mul_neg_iff.mp hopp with ⟨p,q⟩ | ⟨p,q⟩
  · rw [sgn, ite_eq_left p, sgn, ite_eq_right q.not_gt, ite_eq_left q, one_mul, neg_one_mul] at *
    linarith only [a, d, le_abs_self (t-s)]
  · rw [sgn, ite_eq_right p.not_gt, ite_eq_left p, sgn, ite_eq_left q, neg_one_mul, one_mul] at *
    linarith only [a, d, neg_le_abs (t-s)]

theorem exact_near_gap (hf : B.exitMark = .final) (ht : Mesh t) (hs : Mesh s)
    (hopp : t * s < 0) (hd : |(|t-s| - Qval)| ≤ 0)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 4 < |B.trackPath t j - B.trackPath s j| := by
  have hd' : |(|s-t| - Qval)| ≤ 0 := by rwa [abs_sub_comm s t]
  rcases B.end_branch hf ht with a | a
  · linarith [B.exact_central_gap hf ht hs hd a j hj]
  rcases B.end_branch hf hs with b | b
  · rw [abs_sub_comm]
    linarith [B.exact_central_gap hf hs ht hd' b j hj]
  rcases le_total (B.endExcess t) 0 with z | z
  · have g := B.exact_excess_gap hf ht hs hopp hd j hj
    rw [abs_of_nonpos z] at g
    linarith
  · have u := B.exact_excess_sum hf ht hs hopp hd
    rw [abs_of_nonneg z] at u
    have c : |B.endExcess s| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_sub_comm]
    linarith [B.exact_excess_gap hf hs ht (by rwa [mul_comm]) hd' j hj]

private theorem anti_opposite (i : ℤ) : lab i * lab (i+42) < 0 := by
  have a := (lab_mesh i).1.2
  rcases lab_pair i with ⟨p,q⟩ | ⟨p,q⟩
  · exact mul_neg_of_pos_of_neg p (by linarith [le_abs_self (lab i)])
  · exact mul_neg_of_neg_of_pos p (by linarith [neg_le_abs (lab i)])

theorem end_anti_gap (hf : B.exitMark = .final) (i : ℤ)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    39 < |B.trackPath (lab i) j - B.trackPath (lab (i+42)) j| := by
  have d : |(|lab i - lab (i+42)| - Qval)| ≤ 0 := by
    rw [abs_sub_comm (lab i), lab_anti, sub_self, abs_zero]
  linarith [B.exact_near_gap hf (lab_mesh i) (lab_mesh (i+42)) (anti_opposite i) d j hj]

def endJ (i : ℤ) : ℝ :=
  above (B.Z i) (Qval - lab i) + above (B.Z i) (-Qval - lab i)

theorem end_codes (hf : B.exitMark = .final) (i : ℤ) :
    (B.endJ i = 1 ∧ |lab i + B.Z i| < 2) ∨
    (B.endJ i = 0 ∧ lab i ≤ -2 ∧ -2 < B.endExcess (lab i) ∧
      lab i + B.Z i < -Hval + 2) ∨
    (B.endJ i = 2 ∧ 2 ≤ lab i ∧ -2 < B.endExcess (lab i) ∧
      Hval - 2 < lab i + B.Z i) := by
  rcases B.end_branch hf (lab_mesh i) with a | a
  · change |lab i + B.Z i| < 2 at a
    refine .inl ⟨?_, a⟩
    have h₁ : ¬ B.Z i > Qval - lab i := by linarith [abs_lt.mp a]
    have h₂ : B.Z i > -Qval - lab i := by linarith [abs_lt.mp a]
    simp only [endJ, above, Cuts.ind, ite_eq_right h₁, ite_eq_left h₂, zero_add]
  right
  have b := a
  change -2 < sgn (lab i) * (lab i + B.Z i) - Hval at b
  rcases (lab_mesh i).1.cases with h | h
  · rw [sgn, ite_eq_left (show 0 < lab i by linarith), one_mul] at b
    refine .inr ⟨?_, h.1, a, by linarith⟩
    have h₁ : B.Z i > Qval - lab i := by linarith
    have h₂ : B.Z i > -Qval - lab i := by linarith
    norm_num [endJ, above, Cuts.ind, h₁, h₂]
  · have d : lab i < 0 := by linarith
    rw [sgn, ite_eq_right d.not_gt, ite_eq_left d, neg_one_mul] at b
    refine .inl ⟨?_, h.1, a, by linarith⟩
    have h₁ : ¬ B.Z i > Qval - lab i := by linarith
    have h₂ : ¬ B.Z i > -Qval - lab i := by linarith
    simp only [endJ, above, Cuts.ind, ite_eq_right h₁, ite_eq_right h₂, zero_add]

theorem end_outer_partner (hf : B.exitMark = .final) {i : ℤ}
    (hcut : i % 84 ≠ 83) (ho : -2 < B.endExcess (lab i))
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    hStar < |B.trackPath (lab (i+1)) j - B.trackPath (lab (i+42)) j| := by
  have ht := lab_mesh i
  have hs := lab_mesh (i+42)
  have hop : lab (i+42) * lab i < 0 := by rw [mul_comm]; exact anti_opposite i
  have hd : |(|lab (i+42) - lab i| - Qval)| ≤ 4 := by
    rw [lab_anti, sub_self, abs_zero]
    norm_num
  have hr : rho (lab (i+42) - lab i) = Qval := by
    rw [rho_eq_min (hs.1.dist ht.1), lab_anti]
    norm_num [Hval, Qval]
  have b : Qval - 16 ≤ C.Phi (lab i + B.Z (i+42)) := by
    rcases B.end_branch hf hs with u | u
    · change |lab (i+42) + B.Z (i+42)| < 2 at u
      linarith only [hr, C.central_test (hs.1.dist ht.1) u.le]
    · have h : |B.endExcess (lab (i+42))| ≤ 14 :=
        abs_le.mpr ⟨by linarith, (B.end_excess_lt hf hs ht hop hd ho).le⟩
      unfold endExcess at h
      have c := C.outer_test hs.1 (hs.1.dist ht.1) (opposite_direction hop.le) h
      unfold Z
      linarith only [hr, c]
  have d := C.phi_lipschitz (lab (i+1) + B.Z (i+42)) (lab i + B.Z (i+42))
  rw [add_sub_add_right_eq_sub] at d
  have step : |lab (i+1) - lab i| ≤ 4 := by rw [abs_le]; constructor <;> linarith [lab_next hcut]
  have f := B.suffix_gap (lab_mesh (i+1)) hs (B.end_suffix hf hs) j hj
  unfold Z at b d
  unfold hStar
  linarith only [b, abs_le.mp d, f, step]

theorem end_central_partner (hf : B.exitMark = .final) {i : ℤ}
    (hcut : i % 84 ≠ 83) (hc : |lab (i+1) + B.Z (i+1)| < 2)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    hStar < |B.trackPath (lab (i+1)) j - B.trackPath (lab (i+42)) j| := by
  have hd : |(|lab (i+1) - lab (i+42)| - Qval)| ≤ 4 := by
    rw [← lab_anti i, abs_sub_comm (lab (i+42))]
    apply (abs_abs_sub_abs_le _ _).trans
    rw [sub_sub_sub_cancel_right, abs_le]
    constructor <;> linarith [lab_next hcut]
  unfold hStar
  linarith only [B.end_central_gap hf (lab_mesh (i+1)) (lab_mesh (i+42)) hd hc j hj]

private theorem twice_count_not_unit (i : ℤ) :
    2 * (B.Kt (i+1) - B.Kt i) ≠ 1 ∧ 2 * (B.Kt (i+1) - B.Kt i) ≠ -1 := by
  unfold Kt
  constructor <;> intro h
  · have e : 2 * ((B.trackPath (lab (i+1))).K - (B.trackPath (lab i)).K) = 1 := by
      exact_mod_cast h
    omega
  · have e : 2 * ((B.trackPath (lab (i+1))).K - (B.trackPath (lab i)).K) = -1 := by
      exact_mod_cast h
    omega

private theorem close_same_order {x y z : ℝ} (a : hStar < |x - z|)
    (b : hStar < |y - z|) (d : |x - y| < 2 * hStar) :
    above y z = above x z := by
  have h := abs_lt.mp d
  rcases lt_abs.mp a with u|u <;> rcases lt_abs.mp b with v|v
  all_goals
    unfold above Cuts.ind
    split <;> split <;> first | rfl | linarith

theorem end_jump_nonzero (hf : B.exitMark = .final) (hmarks : @GoodMarks C)
    (hmono : ∀ a b : ℤ, a + 41 ≤ b → B.sheet a ≤ B.sheet b)
    {i : ℤ} (hcut : i % 84 ≠ 83) (hjump : B.sheet (i+1) ≠ B.sheet i) :
    B.endJ (i+1) - B.endJ i ≠ 2 * (B.Kt (i+1) - B.Kt i) := by
  intro he
  have a (j : ℕ) (hj : j ≤ B.blockRows.length) : hStar < |B.trackPath (lab i) j - B.trackPath (lab (i+42)) j| := by
    unfold hStar; linarith only [B.end_anti_gap hf i j hj]
  have a' : hStar < |B.Z i - B.Z (i+42)| := a _ le_rfl
  have d := lab_next hcut
  have nz : (B.sheet i : ℝ) ≠ (B.sheet (i+1) : ℝ) := by exact_mod_cast hjump.symm
  let G := ∀ j ≤ B.blockRows.length,
    hStar < |B.trackPath (lab (i+1)) j - B.trackPath (lab (i+42)) j|
  have fail (g : G) (h : B.Kt (i+1) - B.Kt i =
      above (B.Z (i+1)) (B.Z (i+42)) - above (B.Z i) (B.Z (i+42))) : False := by
    apply nz
    linarith only [h, B.count_jump hmarks hmono hjump a g]
  have close (g : G) (h : B.endJ (i+1) = B.endJ i)
      (hh : |B.Z i - B.Z (i+1)| < 2 * hStar) : False := by
    have b : hStar < |B.Z (i+1) - B.Z (i+42)| := g _ le_rfl
    apply fail g
    rw [close_same_order a' b hh]
    linarith only [he, h]
  have hp := B.twice_count_not_unit i
  have u := (B.Z_in i).bounds
  have v := (B.Z_in (i+1)).bounds
  rcases B.end_codes hf i with ⟨x,c⟩ | ⟨x,p,o,f⟩ | ⟨x,p,o,f⟩
  · rcases B.end_codes hf (i+1) with ⟨y,c'⟩ | ⟨y,_⟩ | ⟨y,_⟩
    · apply close (B.end_central_partner hf hcut c') (y.trans x.symm)
      unfold hStar
      exact abs_lt.mpr ⟨by linarith [abs_lt.mp c, abs_lt.mp c'],
        by linarith [abs_lt.mp c, abs_lt.mp c']⟩
    · exact hp.2 (by linarith only [he, x, y])
    · exact hp.1 (by linarith only [he, x, y])
  · have g := B.end_outer_partner hf hcut o
    rcases B.end_codes hf (i+1) with ⟨y,_⟩ | ⟨y,p',_,f'⟩ | ⟨y,p',_,f'⟩
    · exact hp.1 (by linarith only [he, x, y])
    · apply close g (y.trans x.symm)
      have lt := (lab_mesh i).1.2
      have rt := (lab_mesh (i+1)).1.2
      rw [abs_lt]
      unfold hStar
      constructor <;> linarith only [lt, rt, f, f', u, v,
        neg_le_abs (lab i), neg_le_abs (lab (i+1))]
    · have b : hStar < |B.Z (i+1) - B.Z (i+42)| := g _ le_rfl
      have w := (B.Z_in (i+42)).bounds
      have lo : ¬ B.Z i > B.Z (i+42) := by
        unfold hStar at a'
        rcases lt_abs.mp a' with z|z <;> linarith only [z, w, d, f, p']
      have hi : B.Z (i+1) > B.Z (i+42) := by
        unfold hStar at b
        rcases lt_abs.mp b with z|z <;> linarith only [z, w, d, f', p]
      apply fail g
      simp only [above, Cuts.ind, ite_eq_left hi, ite_eq_right lo]
      linarith only [he, x, y]
  · have g := B.end_outer_partner hf hcut o
    rcases B.end_codes hf (i+1) with ⟨y,_⟩ | ⟨_,p',_⟩ | ⟨y,p',_,f'⟩
    · exact hp.2 (by linarith only [he, x, y])
    · linarith only [p, p', d]
    · apply close g (y.trans x.symm)
      have lt := (lab_mesh i).1.2
      have rt := (lab_mesh (i+1)).1.2
      rw [abs_lt]
      unfold hStar
      constructor <;> linarith only [lt, rt, f, f', u, v,
        le_abs_self (lab i), le_abs_self (lab (i+1))]

end C95.TwoRefContext.BlockContext
