module

public import C95.TurnSpan
public import C95.Sec5_OddCycles
public import C95.TurnSuffix

@[expose] public section
noncomputable section

namespace C95.TwoRefContext
open Turn
variable {C : TwoRefContext} {i : ℕ} {t p : ℝ}

private theorem recover_inner (hi : i ≤ C.n) (ht : Label t) (hp : C.Prefix i t p)
    (hz : if 0 < t then p ≤ Hval - C.kappa U_short t
      else -Hval + C.kappa U_short t ≤ p) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled U_short C.n t Y := by
  by_cases h : C.Controlled U_short i t p
  · exact C.controlled_continuation hi ht short_valid hp h
  apply recover_with_cap short_valid hi ht hp
  have hb := ((C.own t).mem i hi).bounds
  rw [Controlled, gap, abs_le] at h
  have hk : C.kappa U_short t ≤ Qval - 2 := (min_le_right _ _).trans short_valid.2
  split at hz <;> rename_i hs <;> simp only [hs, ↓reduceIte] <;>
    by_contra! ho <;> apply h <;> constructor <;> linarith

private theorem recover_large (hi : i < C.n) (ht : Label t) (hp : C.Prefix i t p)
    (hd : C.body[i].size ≤ Hval + 20)
    (hu : C.kappa U_short t ≤ (if 0 < t then C.body[i].u else C.body[i].v)) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled U_short C.n t Y := by
  by_cases h : if 0 < t then p ≤ Hval - C.kappa U_short t
      else -Hval + C.kappa U_short t ≤ p
  · exact recover_inner hi.le ht hp h
  have hk : C.kappa U_short t ≤ Qval - 2 := (min_le_right _ _).trans short_valid.2
  let b : Bool := if 0 < t then false else true
  have hz := hp.2.bounds
  have ha := C.body[i].hu
  have hb := C.body[i].hv
  unfold Row.size at hd
  have he : C.body[i].Legal p b ∧
      (if 0 < t then p + C.body[i].step b ≤ Hval - C.kappa U_short t
       else -Hval + C.kappa U_short t ≤ p + C.body[i].step b) := by
    unfold Row.Legal InStrip
    by_cases hs : 0 < t <;>
      simp only [b, hs, ↓reduceIte, Row.step_up, Row.step_down, abs_le] at h hu ⊢ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨Y, hs, he'⟩ := recover_inner hi ht (C.prefix_step hi hp he.1) he.2
  refine ⟨Y, ?_, he'⟩
  unfold Suffix
  rw [List.drop_eq_getElem_cons hi]
  exact .cons hp.2 b hs

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

theorem all_good : @GoodMarks C := by
  intro S
  exact ⟨⟨S.jump_zero, S.jump_wrap⟩, fun hp {_ _} hs ht hd => S.strong_rise hs ht hd hp⟩

private theorem recover_gap
    (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s : ℝ} (ht : Mesh t) (hs : Mesh s)
    (hdir : 0 ≤ t * (t - s)) (hanti : |t - s| = Qval)
    (hu : C.kappa U_short t ≤ (if 0 < t then R.row.u else R.row.v))
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    39 < |B.trackPath s j - B.trackPath t j| := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  have hp := B.track_end_prefix ht
  rw [he] at hp
  have hd' : R.row.size ≤ Hval + 20 := by
    rw [k, tau, abs_le] at hd
    linarith
  obtain ⟨Y, hy, hc⟩ := recover_large R.hi ht.1 hp hd' hu
  have hb := C.short_budget ht.1
  have ha := C.accurate_end ht.1 (by simpa using hp.append hy) hc hb.1 hb.2
  rw [← he] at hy
  have hgap := B.suffix_gap hs ht hy j hj
  have hh : |t-s| ≤ Hval := by linarith
  have hl : rho (t - s) - 4 - 2 ≤ C.Phi (s + Y) := by
    rcases ha with ha | ha
    · exact C.central_test hh ha
    · exact C.outer_test ht.1 hh hdir ha
  rw [rho_eq_abs hanti.le, hanti] at hl
  linarith only [hl, hgap]

private theorem positive_partner
    (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s : ℝ} (ht : Mesh t) (hs : Mesh s)
    (htp : 0 < t) (hsm : s < 0) (hpair : t - s = Qval)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    39 < |B.trackPath s j - B.trackPath t j| := by
  have hr : |t-s| = Qval := by rw [abs_of_pos (by linarith), hpair]
  by_cases hu : C.kappa U_short t ≤ R.row.u
  · exact B.recover_gap hexit hd ht hs
      (opposite_direction (mul_nonpos_of_nonneg_of_nonpos htp.le hsm.le)) hr
      (ite_eq_left htp ▸ hu) j hj
  have hv : C.kappa U_short s ≤ R.row.v := by
    have a := (C.kappa_bounds ht.1 short_valid).2.2
    have b := (C.kappa_bounds hs.1 short_valid).2.2
    rw [abs_of_pos htp] at a
    rw [abs_of_neg hsm] at b
    rw [k, tau, Row.size, abs_le] at hd
    linarith
  rw [abs_sub_comm]
  exact B.recover_gap hexit hd hs ht
    (opposite_direction (mul_nonpos_of_nonpos_of_nonneg hsm.le htp.le))
    (by rwa [abs_sub_comm]) (by rwa [ite_eq_right hsm.not_gt]) j hj

theorem row_partner_gap
    (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (i : ℤ) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    39 < |B.trackPath (lab (i+42)) j - B.trackPath (lab i) j| := by
  rcases lab_pair i with ⟨h, e⟩ | ⟨h, e⟩
  · have a := abs_le.mp (lab_mesh i).1.2
    exact B.positive_partner hexit hd (lab_mesh i) (lab_mesh (i+42)) h
      (by linarith) (by linarith) j hj
  · have a := abs_le.mp (lab_mesh i).1.2
    rw [abs_sub_comm]
    exact B.positive_partner hexit hd (lab_mesh (i+42)) (lab_mesh i)
      (by linarith) h (by linarith) j hj

end BlockContext
end C95.TwoRefContext
