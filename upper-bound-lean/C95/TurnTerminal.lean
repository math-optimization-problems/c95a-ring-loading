module

public import C95.TurnMoving
public import C95.TurnTests

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

theorem last_cut (hf : B.exitMark = .final) (hm : @GoodMarks C)
    (i : ℤ) (hi : i%84 = 83) (hn : B.sheet (i+1) = B.sheet i) :
    B.lastValue (i+1) - B.lastValue i ≤ 1 := by
  obtain ⟨h₁,h₂,_⟩ := lab_cut hi
  have g {m : ℤ} (h : |lab m| = 43) : B.TurnGap (lab m) 0 := by
    apply B.last_test hf (lab_mesh m) (by norm_num [InStrip, Hval])
    rw [add_zero]
    linarith only [C.phi_lower (z:=lab m) (d:=43) h.ge (by linarith)]
  have hi₁ := g (m:=i) (by rw [h₁]; norm_num)
  have hi₂ := g (m:=i+1) (by rw [h₂]; norm_num)
  have hz := B.turn_nojump hm hn hi₁ hi₂ (C.edgeBudget_bounds _ _).1
  have a : B.endJ i = above (B.Z i) 0 + 1 := by
    rcases B.end_codes hf i with ⟨e,x⟩ | ⟨_,x,_⟩ | ⟨e,_,_,x⟩
    · have h : ¬ B.Z i > 0 := by linarith [abs_lt.mp x]
      rw [e, above, Cuts.ind, ite_eq_right h, zero_add]
    · linarith
    · have h : B.Z i > 0 := by linarith
      rw [e, above, Cuts.ind, ite_eq_left h]; norm_num
  have b : B.endJ (i+1) = above (B.Z (i+1)) 0 := by
    rcases B.end_codes hf (i+1) with ⟨e,x⟩ | ⟨e,_,_,x⟩ | ⟨_,x,_⟩
    · have h : B.Z (i+1) > 0 := by linarith [abs_lt.mp x]
      rw [e, above, Cuts.ind, ite_eq_left h]
    · have h : ¬ B.Z (i+1) > 0 := by linarith
      rw [e, above, Cuts.ind, ite_eq_right h]
    · linarith
  have ub : above (B.Z i) 0 ≤ 1 := by unfold above Cuts.ind; split <;> norm_num
  have lb : 0 ≤ above (B.Z (i+1)) 0 := by unfold above Cuts.ind; split <;> norm_num
  rw [lastValue, lastValue, period_cut hi, Int.cast_add, Int.cast_one]
  linarith only [a,b,hz,ub,lb]

private def lastTop (m : ℤ) := Qval - lab m
private def lastLift (m : ℤ) := Qval - loc m

private theorem last_rep (m : ℤ) : Rep 0 0 (lastTop m) (lastLift m) := by
  have a := abs_le.mp (lab_mesh m).1.2
  refine ⟨?_,?_,period m,?_⟩
  · unfold lastTop; linarith
  · unfold lastTop; linarith
  · unfold lastTop lastLift
    rw [add_zero]
    linarith only [lab_unroll m]

private theorem last_bottom (m : ℤ) : lastTop m - Hval = -Qval - lab m := by
  unfold lastTop
  norm_num [Qval,Hval]
  ring

private theorem last_far (hf : B.exitMark = .final) (m : ℤ) :
    OwnFar (B.Z m) (lastTop m) Hval 0 0 := by
  refine ⟨?_,by intros;linarith [hFormal_min Hval],by intros;linarith [hFormal_min Hval]⟩
  rw [Far, last_bottom m, lastTop]
  have hmax := hFormal_max Hval
  have e : B.exitVertex = C.n := by rw [exitVertex,hf];rfl
  have p := B.track_end_prefix (lab_mesh m)
  rw [Prefix,e,n,List.take_length] at p
  unfold Z
  rw [lt_abs,lt_abs]
  rcases C.endpoint_alternative p with h|h
  · exact ⟨.inr (by linarith [abs_lt.mp h, C.r_lt]),.inl (by linarith [abs_lt.mp h, C.r_lt])⟩
  rcases lt_abs.mp h with h|h
  · exact ⟨.inl (by linarith [C.f_lt]),.inl (by linarith [C.f_lt])⟩
  exact ⟨.inr (by linarith [C.f_lt]),.inr (by linarith [C.f_lt])⟩

private theorem last_J (m : ℤ) :
    Turn.J (B.Z m) (lastTop m) (lastLift m) 0 Hval = B.endJ m + (period m : ℝ) := by
  rw [Turn.J, cnt, last_bottom m]
  have e : (lastTop m - lastLift m) / (Hval + 0) = (period m : ℝ) := by
    apply (div_eq_iff (by norm_num [Hval] : Hval + 0 ≠ 0)).mpr
    unfold lastTop lastLift
    rw [add_zero]
    linarith only [lab_unroll m]
  rw [e]
  rfl

private theorem equal_range {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (h : ∀ m : ℤ, a ≤ m → m < b → f (m + 1) = f m) : f b = f a := by
  suffices ∀ n : ℕ, a + (n : ℤ) ≤ b → f (a + (n : ℤ)) = f a by
    have e := this (b - a).toNat (by omega)
    rwa [show a + ((b - a).toNat : ℤ) = b by omega] at e
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h'
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by omega)]
    exact ih (by omega)

private theorem test_shift' {p v : ℝ} {i : ℤ}
    (hi : |lab i - p| ≤ 14) (g : B.TurnGap (lab i) (v - p)) :
    above (B.Z i) (v - lab i) = above (B.Z i) (v - p) := by
  have h : C.testGap < |B.Z i - (v - p)| := B.turn_far g
  have a := abs_le.mp hi
  have g₀ := C.gap_ge
  unfold above Cuts.ind
  rcases lt_abs.mp h with h | h <;> split <;> split <;> first | rfl | linarith

theorem exclude_final (hf : B.exitMark = .final) : False := by
  have hm : @GoodMarks C := all_good
  have hb : Bounds 0 Hval 0 := by norm_num [Bounds, hFormal, Hval]
  rcases B.sheet_mono_or_spike hm with hmono | hsp
  · obtain ⟨i, hn⟩ := terminalHalf B.sheet B.lastValue B.sheet_period
      (B.sheet_step hm) hmono B.last_period (B.last_edges hf hm hmono) (B.last_cut hf hm)
    have hd : 37 ≤ lastLift i - lastLift (i + 42) := by
      unfold lastLift
      rw [loc_anti]
      linarith
    refine B.turn_half_contradiction hm hb last_rep (B.last_far hf) hd
      (fun j hj => by rw [abs_sub_comm]; exact B.end_anti_gap hf i j hj)
      (fun m a b => (hn m a b).1) ?_
    intro m a b
    obtain ⟨h, hc⟩ := hn m a b
    obtain ⟨_, _, he, _⟩ := B.last_edges hf hm hmono m m le_rfl (by omega) rfl hc hc
    rw [h, sub_self, mul_zero, sub_eq_zero] at he
    rw [B.last_J, B.last_J]
    exact he
  · obtain ⟨S⟩ := hsp
    have hrange : S.start ≤ S.mid - 1 ∧ S.mid + 1 ≤ S.start + 42 := by
      have hs := S.hstart
      have hmi := S.hmid
      cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hs hmi <;> omega
    have hstep (m : ℤ) (hm1 : S.start ≤ m) (hm2 : m < S.start + 42)
        (hne1 : m ≠ S.mid - 1) (hne2 : m ≠ S.mid) :
        B.lastValue (m + 1) = B.lastValue m := by
      have hcut : m % 84 ≠ 83 := S.no_cut m hm1 hm2
      have hsh : B.sheet (m + 1) = B.sheet m := by
        rw [S.sheet_flat (m + 1) (by omega) (by omega) (by omega),
          S.sheet_flat m hm1 (by omega) hne2]
      have hp : |lab m| ≤ Qval := (lab_mesh m).1.2.trans (by norm_num [Qval])
      have hd1 : |lab m - lab m| ≤ 14 := by rw [sub_self, abs_zero]; norm_num
      have hd2 : |lab (m + 1) - lab m| ≤ 14 := by
        rw [abs_le]; constructor <;> linarith [lab_next hcut]
      obtain ⟨u, _, hu⟩ := B.last_coefficient hf hm hp (v := Qval) (by norm_num [Qval])
      obtain ⟨v, _, hv⟩ := B.last_coefficient hf hm hp (v := -Qval) (by norm_num [Qval])
      have hdiff : B.lastValue (m + 1) - B.lastValue m =
          (u + v) * ((B.sheet m : ℝ) - B.sheet (m + 1)) := by
        rw [lastValue, lastValue, endJ, endJ, period_next hcut, add_mul]
        linarith only [hu m hd1 hd2, hv m hd1 hd2]
      rw [hsh, sub_self, mul_zero, sub_eq_zero] at hdiff
      exact hdiff
    have hbridge : B.lastValue (S.mid + 1) = B.lastValue (S.mid - 1) := by
      have hlabs : (lab (S.mid - 1) = -2 ∧ lab (S.mid + 1) = 3) ∨
          (lab (S.mid - 1) = -3 ∧ lab (S.mid + 1) = 2) := by
        have hi0 := S.hi₀
        have hmi := S.hmid
        cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hi0 hmi
        · right
          have h1 : (S.mid - 1) % 84 = 40 := by omega
          have h2 : (S.mid + 1) % 84 = 42 := by omega
          exact ⟨by norm_num [lab, g, h1], by norm_num [lab, g, h2]⟩
        · left
          have h1 : (S.mid - 1) % 84 = 41 := by omega
          have h2 : (S.mid + 1) % 84 = 43 := by omega
          exact ⟨by norm_num [lab, g, h1], by norm_num [lab, g, h2]⟩
      let p := (lab (S.mid - 1) + lab (S.mid + 1)) / 2
      have hp : |p| ≤ Qval := by
        unfold p; rcases hlabs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num [Qval]
      have hd1 : |lab (S.mid - 1) - p| ≤ 14 := by
        unfold p; rcases hlabs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
      have hd2 : |lab (S.mid + 1) - p| ≤ 14 := by
        unfold p; rcases hlabs with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
      have hper : period (S.mid + 1) = period (S.mid - 1) := by
        have hc1 := S.no_cut (S.mid - 1) hrange.1 (by omega)
        have hc2 := S.no_cut S.mid (by omega) (by omega)
        have p1 := period_next hc1
        rw [show S.mid - 1 + 1 = S.mid by omega] at p1
        exact (period_next hc2).trans p1
      have hside (v : ℝ) (hv : |v| = Qval) :
          above (B.Z (S.mid + 1)) (v - lab (S.mid + 1)) -
          above (B.Z (S.mid - 1)) (v - lab (S.mid - 1)) =
          B.Kt (S.mid + 1) - B.Kt (S.mid - 1) := by
        have g1 := B.last_offset hf hp hv hd1
        have g2 := B.last_offset hf hp hv hd2
        rw [B.test_shift' hd1 g1, B.test_shift' hd2 g2]
        exact B.turn_close_pair (P := 16) (Q := 16) (by linarith [S.X_bridge]) g1 g2
          (by linarith [C.budget_ge]) (by linarith [C.budget_ge])
      have h1 := hside Qval (by norm_num [Qval])
      have h2 := hside (-Qval) (by norm_num [Qval])
      rw [lastValue, lastValue, endJ, endJ, hper]
      linarith only [h1, h2]
    have hleft := equal_range (f := B.lastValue) hrange.1 (fun m a b => hstep m a (by omega) (by omega) (by omega))
    have hright := equal_range (f := B.lastValue) hrange.2 (fun m a b => hstep m (by omega) b (by omega) (by omega))
    have hall : B.lastValue (S.start + 42) = B.lastValue S.start :=
      hright.trans (hbridge.trans hleft)
    have hd : 37 ≤ lastLift S.start - lastLift (S.start + 42) := by
      unfold lastLift; rw [loc_anti]; linarith
    have hsh_ends : B.sheet (S.start + 42) = B.sheet S.start := by
      rw [S.sheet_flat (S.start + 42) (by omega) le_rfl (by omega),
        S.sheet_flat S.start le_rfl (by omega) (by omega)]
    refine B.turn_half_contradiction_ends hm hb last_rep (B.last_far hf) hd
      (fun j hj => by rw [abs_sub_comm]; exact B.end_anti_gap hf S.start j hj) hsh_ends ?_
    rw [B.last_J, B.last_J]
    exact hall

end C95.TwoRefContext.BlockContext
