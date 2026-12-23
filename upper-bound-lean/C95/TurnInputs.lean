module

public import C95.TurnFoldExit
public import C95.Sec5_OddCycles
public import C95.TurnAlgebra
public import C95.TurnGap

@[expose] public section
noncomputable section
namespace C95.TwoRefContext
variable {C : TwoRefContext} {s t u x y L : ℝ}

private theorem fold_compare {i : ℕ} {a d : List Row} {p q z : ℝ}
    (he : C.body = a ++ d ++ C.body.drop i)
    (ha : Bridge a (C.w+t) p) (hd : Bridge d q x) (hc : C.FoldCost i t z L) :
    Qval-L < |p-q| + |x-z| := by
  obtain ⟨Y, K, ⟨r, w, v, b, h, hr, hw, hk⟩, hp⟩ := hc
  have eq : C.body = a ++ d ++ r ++ w := by
    rw [List.append_assoc (a ++ d), ← h]
    exact he
  have h' := C.splice_three_bridges eq ha hd hr.bridge hw
  linarith only [h', hk, hp]

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

def Divided (R : C.RowMark) (t u : ℝ) : Prop :=
  ∃ v P1 Q1 P2 Q2 : ℝ, Mesh v ∧ ((t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t)) ∧
    P1 ≤ C.trialBudget ∧ Q1 ≤ C.trialBudget ∧ P1 + Q1 ≤ 84 - C.threshold - |v - t| ∧
    P2 ≤ C.trialBudget ∧ Q2 ≤ C.trialBudget ∧ P2 + Q2 ≤ 84 - C.threshold - |u - v| ∧
    R.FoldBoundary2 t v P1 Q1 ∧ R.FoldBoundary2 u v P2 Q2

def FlatTest (t v : ℝ) : Prop :=
  ∃ y P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P + Q ≤ 84 - C.threshold - |v - t| ∧
    B.TurnGap t y P ∧ B.TurnGap v y Q ∧
    Turn.I (B.trackPath v).z y = Turn.I (B.trackPath t).z y

def FoldPair (d t u x : ℝ) : Prop :=
  hFormal d < |(B.trackPath t).z - x| ∧ hFormal d < |(B.trackPath u).z - x| ∧
  ((∃ y P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P+Q ≤ 2*C.edgeBudget t u ∧
    B.TurnGap t y P ∧ B.TurnGap u y Q ∧
    Turn.I (B.trackPath u).z x - Turn.I (B.trackPath t).z x =
    Turn.I (B.trackPath u).z y - Turn.I (B.trackPath t).z y) ∨
  (∃ v, Mesh v ∧ ((t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t)) ∧ |t-u| ≤ 2 ∧ Middle t u ∧
    B.FlatTest t v ∧ B.FlatTest u v ∧ Turn.I (B.trackPath u).z x = Turn.I (B.trackPath t).z x))

private theorem fold_z_mem (ht : Mesh t) : InStrip (B.trackPath t).z :=
  (B.trackPath t).path (B.track_spec ht).1 |>.mem _ le_rfl

theorem formal_bound (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hc : C.FoldCost (R.idx+1) t x L) :
    Qval-L < |(B.trackPath t).z - (x - R.row.step b)| := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take B.blockRows.length le_rfl
  rw [List.take_length] at hf
  have ha := (B.track_prefix ht).append hf
  have hd := (Run.nil (B.fold_z_mem ht)).reach R.row b
  have eq : C.body = (C.body.take B.entVertex ++ B.blockRows) ++ ([] ++ [R.row]) ++
      C.body.drop (R.idx+1) := by
    have h := B.split_body
    rw [he, List.drop_eq_getElem_cons R.hi] at h
    simpa only [List.append_assoc, List.singleton_append, List.nil_append, RowMark.row] using h
  have h := fold_compare eq ha.bridge hd hc
  change Qval-L < |(B.trackPath t).z - (B.trackPath t).z| +
    |(B.trackPath t).z + R.row.step b - x| at h
  rw [sub_self, abs_zero, zero_add] at h
  rw [show (B.trackPath t).z - (x - R.row.step b) =
    (B.trackPath t).z + R.row.step b - x by ring]
  exact h

private theorem formal_far (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hc : C.FoldCost (R.idx+1) t x L) (hl : L ≤ Qval-hFormal R.row.size) :
    hFormal R.row.size < |(B.trackPath t).z - (x - R.row.step b)| := by
  linarith [B.formal_bound hexit ht b hc]

private theorem fold_backward (hy : InStrip y) {j : ℕ} (hj : j ≤ B.blockRows.length) :
    Strip (B.blockRows.drop j) (B.runBlockBackward y j) y := by
  have h := ((B.runBlockBackward y).path (B.backward_spec hy).1).drop j hj
  change Strip _ _ (B.runBlockBackward y).z at h
  rwa [B.backward_end] at h

private theorem folded_pre {P : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (hy : InStrip y) (hc : C.FoldCost R.idx t y P) :
    B.TurnGap t y P := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  refine ⟨hy, ?_⟩
  intro j hj
  have eq : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      B.blockRows.drop j ++ C.body.drop R.idx := by
    rw [List.append_assoc (C.body.take _), List.take_append_drop, ← he]
    exact B.split_body
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take j hj
  have hg := B.fold_backward hy hj
  have h := fold_compare eq ((B.track_prefix ht).append hf).bridge hg.bridge hc
  rw [sub_self, abs_zero, add_zero] at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j| at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j|
  exact h

private theorem folded_post {P : ℝ} (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (ht : Mesh t) (b : Bool) (hy : InStrip y) (hc : C.FoldCost (R.idx+1) t x L)
    (hl : L + |y - (x - R.row.step b)| ≤ P) : B.TurnGap t y P := by
  have he : B.exitVertex = R.idx := by rw [exitVertex, hexit]; rfl
  refine ⟨hy, ?_⟩
  intro j hj
  have hh : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      (B.blockRows.drop j ++ [R.row]) ++ C.body.drop (R.idx+1) := by
    have h := B.split_body
    rw [he, List.drop_eq_getElem_cons R.hi] at h
    rw [List.append_assoc (C.body.take _), ← List.append_assoc (B.blockRows.take j),
        List.take_append_drop]
    simpa only [List.append_assoc, List.singleton_append, RowMark.row] using h
  have hf := ((B.trackPath t).path (B.track_spec ht).1).take j hj
  have hg := B.fold_backward hy hj
  have h := fold_compare hh ((B.track_prefix ht).append hf).bridge (hg.reach R.row b) hc
  rw [show y + R.row.step b - x = y - (x - R.row.step b) by ring] at h
  change Qval-L < |B.trackPath t j - B.runBlockBackward y j| + |y - (x-R.row.step b)| at h
  change Qval-P < |B.trackPath t j - B.runBlockBackward y j|
  linarith only [h, hl]

private theorem fold_terminal {P : ℝ} (h : B.TurnGap t y P) : Qval-P < |(B.trackPath t).z-y| := by
  have he := h.2 B.blockRows.length le_rfl
  change Qval-P < |(B.trackPath t).z-(B.runBlockBackward y).z| at he
  rwa [B.backward_end] at he

private theorem fold_const {a b K : ℝ} (ha : InStrip a) (hb : InStrip b)
    (he : Hval-K ≤ |y|) (h : K < |a-y|) (h' : K < |b-y|) :
    Turn.I a y - Turn.I b y = 0 := by
  have hne : y ≤ -Hval+K ∨ Hval-K ≤ y := by
    rcases le_abs.mp he with h | h
    · exact .inr h
    · left; linarith
  unfold Turn.I
  rcases hne with hne|hne <;> split <;> split <;> first
    | exact sub_self _
    | rcases lt_abs.mp h with g|g <;> rcases lt_abs.mp h' with j|j <;>
        linarith [ha.bounds, hb.bounds]

private theorem equal_test {d : ℝ} (hf : hFormal d < |(B.trackPath t).z-x|)
    (hf' : hFormal d < |(B.trackPath u).z-x|)
    (gt : B.TurnGap t x (C.edgeBudget t u)) (gu : B.TurnGap u x (C.edgeBudget t u)) :
    B.FoldPair d t u x := by
  have ep := (C.edgeBudget_bounds t u).2
  exact ⟨hf,hf',.inl ⟨_,_,_,ep,ep,by linarith,gt,gu,rfl⟩⟩

private theorem equal_test2 {d P Q : ℝ} (hf : hFormal d < |(B.trackPath t).z-x|)
    (hf' : hFormal d < |(B.trackPath u).z-x|)
    (hp : P ≤ C.trialBudget) (hq : Q ≤ C.trialBudget) (hpq : P + Q ≤ 2 * C.edgeBudget t u)
    (gt : B.TurnGap t x P) (gu : B.TurnGap u x Q) :
    B.FoldPair d t u x :=
  ⟨hf, hf', .inl ⟨x, P, Q, hp, hq, hpq, gt, gu, rfl⟩⟩

private theorem folded_replace {d P Q : ℝ} (ht : Mesh t) (hu : Mesh u)
    (hf : hFormal d < |(B.trackPath t).z-x|) (hf' : hFormal d < |(B.trackPath u).z-x|)
    (hx : ¬ InStrip x) (ep : P ≤ C.trialBudget) (eq : Q ≤ C.trialBudget)
    (pq : P+Q ≤ 2*C.edgeBudget t u)
    (ne : Hval-Qval+P ≤ |y|) (ne' : Hval-Qval+Q ≤ |y|)
    (gt : B.TurnGap t y P) (gu : B.TurnGap u y Q) :
    B.FoldPair d t u x := by
  refine ⟨hf, hf', .inl ⟨y, P,Q,ep,eq,pq,gt,gu,?_⟩⟩
  have hx' : Hval-25 ≤ |x| := by unfold InStrip at hx; linarith
  have a : Hval-(Hval-|y|) ≤ |y| := by linarith
  rw [fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) hx' (by linarith [hFormal_min d]) (by linarith [hFormal_min d]),
      fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) a (by linarith [B.fold_terminal gu])
        (by linarith [B.fold_terminal gt])]

theorem turn_gap (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (hr : Qval ≤ rho (s - t)) (hdir : 0 ≤ s * (s - t)) (b : Bool) :
    hFormal R.row.size < |(B.trackPath t).z - (R.x s - R.row.step b)| := by
  have h : |s-t|=Qval := by
    rw [rho_eq_min (hs.1.dist ht.1),le_min_iff] at hr;linarith
  exact B.formal_far hexit ht b (R.fold_true_cost hd (B.exit_eighteen hexit) hs ht
    (by linarith) (.inl ⟨h.ge,by linarith⟩) hdir) le_rfl

private theorem flat_pre2 (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {t v P Q : ℝ} (ht : Mesh t) (hv : Mesh v)
    (hp : P ≤ C.trialBudget) (hq : Q ≤ C.trialBudget)
    (hpq : P + Q ≤ 84 - C.threshold - |v - t|)
    (r : R.FoldBoundary2 t v P Q) : B.FlatTest t v := by
  obtain ⟨y, hy, nearP, nearQ, h, g⟩ := r
  have a := B.folded_pre hexit ht hy h
  have c := B.folded_pre hexit hv hy g
  refine ⟨y, P, Q, hp, hq, hpq, a, c, sub_eq_zero.mp ?_⟩
  exact fold_const (B.fold_z_mem hv) (B.fold_z_mem ht) (K := Hval - |y|) (by linarith)
    (by linarith [B.fold_terminal c]) (by linarith [B.fold_terminal a])

private theorem fold_symm {d : ℝ} (h : B.FoldPair d t u x) : B.FoldPair d u t x := by
  obtain ⟨hp,hm,ho⟩ := h
  rcases ho with ⟨y,P,Q,ep,eq,pq,ht,hu,he⟩|⟨v,hv,mid,h2,m,a,b,e⟩
  case inr =>
    exact ⟨hm,hp,.inr ⟨v,hv,mid.symm,by rwa [abs_sub_comm],by unfold Middle at *;tauto,b,a,e.symm⟩⟩
  unfold FoldPair
  rw [C.edgeBudget_comm u t]
  refine ⟨hm, hp, .inl ⟨y,Q,P,eq,ep,by linarith,hu,ht,?_⟩⟩
  simpa only [neg_sub] using congrArg Neg.neg he


private theorem cut_follow {i : ℕ} {p z y D : ℝ} (hi : i ≤ C.n)
    (hp : InStrip p) (hz : C.Suffix i z y) (hu : |p-z| < Nval-D) :
    C.FoldRoute i p y D ∨ ∃ x, C.Suffix i p x ∧ |x-y| < Nval-D := by
  induction hi using Nat.decreasingInduction generalizing p z with
  | self =>
    unfold Suffix n at hz ⊢
    rw [List.drop_length] at hz ⊢
    exact .inr ⟨p,.nil hp,by rwa [← (show z=y from hz.1)]⟩
  | of_succ i hi ih =>
    rcases le_or_gt |p-z| D with h|h
    · exact .inl ⟨[],_,p,z,rfl,.nil hp,hz,h⟩
    unfold Suffix at hz
    rw [List.drop_eq_getElem_cons hi] at hz
    obtain ⟨hz,c,hc⟩ := run_cons.mp hz
    obtain ⟨b,hb,_,hd⟩ := follow_other_step (C.size_bounds i hi).2 hp hz
      (show C.body[i].Legal z c from hc.start) h hu
    rcases ih hb hc hd with g|⟨x,hx,g⟩
    · exact .inl (C.fold_prepend hi hp b g)
    exact .inr ⟨x,by unfold Suffix;rw [List.drop_eq_getElem_cons hi];exact .cons hp b hx,g⟩

private theorem zero_projection {R : C.RowMark} (pos : Bool) (high : 8 < tau R.row)
    (hl : R.row.size < R.excGap pos) :
    R.x (large pos) = R.input (large pos)+R.row.step pos := by
  have ph : |p0 R.row| ≤ tau R.row := (p0_abs _).trans (max_le le_rfl (by linarith))
  have hsmall := (R.mem (small_mesh pos)).bounds
  have e : projBit R.row (R.input (large pos)) = pos := by
    unfold projBit
    unfold RowMark.excGap at hl
    rw [abs_le] at ph
    unfold tau at ph
    cases pos
    · simp only [face,Bool.false_eq_true,ite_false] at hl
      exact decide_eq_false (by linarith)
    simp only [face,ite_true] at hl
    exact decide_eq_true (by linarith)
  rw [RowMark.x,projVal,e]

private theorem retrospective_upper_B2 {R : C.RowMark} (hd : Hval < R.row.size) (pos : Bool)
    (hl : R.row.size < R.excGap pos) (ha : C.A (large pos) ≤ 2) :
    |R.input (small pos) - R.input (large pos)| < Nval - qval + 4 := by
  have ht := (large_mesh pos).1
  have hp := (R.controlled (large_mesh pos)).path
  have budget : C.Budget U_short (large pos) 2 := by
    rw [Budget, kappa, sub_le_comm, le_min_iff]
    unfold U_short
    refine ⟨le_rfl, ?_, ?_⟩ <;> linarith [C.f_lt, C.f_pos, C.A_bounds (large pos), ht.2]
  have recov : ∃ Y, C.Suffix R.idx (R.input (large pos)) Y ∧ Accurate (large pos) Y 2 := by
    by_cases hc : C.Controlled U_short R.idx (large pos) (R.input (large pos))
    · exact C.accurate_suffix R.hi.le ht short_valid hp hc budget
    have hs : 0 < face pos (R.input (large pos)) := by
      have h₀ := (face_strip pos (R.mem (small_mesh pos))).bounds
      unfold RowMark.excGap at hl
      linarith
    have hg : Nval - C.kappa U_short (large pos) <
        |R.input (large pos) - C.own (large pos) R.idx| := lt_of_not_ge hc
    have hk : C.kappa U_short (large pos) ≤ Qval - 2 := min_le_right _ _
    have hm := ((C.own (large pos)).mem R.idx R.hi.le).bounds
    have side : if 0 < large pos then R.input (large pos) ≤ C.own (large pos) R.idx
        else C.own (large pos) R.idx ≤ R.input (large pos) := by
      cases pos
      · rw [ite_eq_right (by norm_num [large, Qval] : ¬ 0 < large false)]
        change 0 < R.input (large false) at hs
        rcases lt_abs.mp hg with h | h <;> linarith
      · rw [ite_eq_left (by norm_num [large, Qval] : 0 < large true)]
        change 0 < -R.input (large true) at hs
        rcases lt_abs.mp hg with h | h <;> linarith
    obtain ⟨Y, hy, hY⟩ := recover_with_cap short_valid R.hi.le ht hp side
    exact ⟨Y, hy, C.accurate_end ht (by simpa using hp.append hy) hY budget.1 budget.2⟩
  obtain ⟨Y, hy, hY⟩ := recov
  have prev (j : ℕ) (hj : j ≤ R.idx) : C.Suffix j (C.height j (large pos)) Y := by
    induction hj using Nat.decreasingInduction with
    | self => exact hy
    | of_succ j hj ih =>
      have hj' : j < C.n := hj.trans R.hi
      unfold Suffix
      rw [List.drop_eq_getElem_cons hj']
      exact Run.cons (C.track hj'.le (large_mesh pos)).path.2 _
        (by rw [← C.height_step hj']; exact ih)
  have hs := (small_mesh pos).1
  have dist := ht.dist hs
  have hd' := ht.direction (by cases pos <;> norm_num [large, small, Qval] :
      |small pos| ≤ |large pos|)
  have lower (j : ℕ) (hj : j < R.idx) :
      rho (large pos - small pos) - 4 <
      |C.height j (small pos) - C.height j (large pos)| := by
    have h := C.suffix_test ht dist hd'
      (C.track (hj.trans R.hi).le (small_mesh pos)).path.bridge (prev j hj.le) hY
    linarith
  have h := C.joint_upper (P := fun j => C.height j (small pos))
    (Q := fun j => C.height j (large pos)) (L := 4) R.hi.le dist (by norm_num)
    (C.height_start (small_mesh pos)) (C.height_start (large_mesh pos)) lower
    (fun j _ hj => ⟨C.rule j hj, (C.rule_spec hj).mono, C.height_step hj _, C.height_step hj _⟩)
  rw [rho_sub_comm, exc_rho] at h
  exact h

private theorem extra_strip_wide (he : B.exitMark = .row R.idx R.hi R.marked)
    (h8 : 8 < tau R.row) (h12 : 12 + 2 * C.r < tau R.row) :
    ∃ pos, R.row.size < R.excGap pos ∧ ∃ s y, C.Suffix (R.idx + 1) s y ∧
      C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size ∧ R.row.size < Nval - Qval := by
  have hd8 : Hval + 8 < R.row.size := by unfold tau at h8; linarith
  have hd_up : R.row.size < Nval - Qval := by linarith [R.d_upper]
  obtain ⟨pos, hl, _⟩ := B.exit_decrease8 he hd8
  rcases B.alternative8 he hd8 (!pos) with h | h
  · have hq : ∃ q : Bool, R.row.size < R.excGap q ∧ C.A (large q) ≤ 2 := by
      by_cases ha : C.A (large pos) ≤ 2
      · exact ⟨pos, hl, ha⟩
      · refine ⟨!pos, h.1, ?_⟩
        have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2 * C.f := C.total_deficit
        cases pos <;> norm_num [A, large, Qval] at ha ⊢ <;> linarith [C.f_lt]
    obtain ⟨q, hql, hqa⟩ := hq
    have hp_dec : R.row.size < R.excGap (!q) := by
      cases pos <;> cases q <;> first | exact hl | exact h.1
    have hleg := R.small_legal q hql
    obtain ⟨y, hy⟩ := C.continue_strip R.hi hleg
    have ho : C.Outer (small q) y := by
      have hpre := C.prefix_step R.hi (R.controlled (small_mesh q)).path hleg
      rcases C.endpoint_alternative (by simpa using hpre.append hy :
          Strip C.body (C.w + small q) y) with hc | ho
      · have hbr := C.central_bridge_q R.hi (R.controlled (large_mesh q)).path
          (R.small_in q hql) hy hc (exc_dist q)
        change qval - 2 * C.r < |(|R.input (large q) - R.input (small q)| - R.row.size)| at hbr
        have hub := retrospective_upper_B2 (by linarith) q hql hqa
        rw [abs_sub_comm (R.input (large q)), ← R.abs_excGap,
          abs_of_pos (sub_pos.mpr (hql.trans_le (le_abs_self _)))] at hbr
        rw [← R.abs_excGap] at hub
        unfold tau at h12
        linarith [le_abs_self (R.excGap q)]
      · exact ho
    have hsh : |R.input (large (!q)) - R.input (small q)| ≤ R.row.size := by
      cases q
      · rw [abs_sub_comm]
        exact R.short8 hd8 (small_mesh false) (large_mesh true) (by norm_num [Across, small, large, Qval])
      · exact R.short8 hd8 (large_mesh false) (small_mesh true) (by norm_num [Across, small, large, Qval])
    refine ⟨!q, hp_dec, R.input (small q) + R.row.step (!q), y, hy, by rwa [Bool.not_not], ?_, hd_up⟩
    rw [add_sub_add_right_eq_sub]
    exact hsh
  · obtain ⟨s, y, hy, ho, hg⟩ := R.extra_tracked8 hd8 pos hl h.1 (B.ent_inc _ h.2.2).1
    exact ⟨pos, hl, s, y, hy, ho, hg, hd_up⟩

private theorem large_small_price (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hh : 16 < tau R.row) {s v : ℝ} (hs : Mesh s) (hs43 : |s| = 43) (hv : |v| ≤ 3) :
    C.FoldCost (R.idx + 1) v (R.x s) 13 := by
  have high : Hval + 16 < R.row.size := by unfold tau at hh; linarith
  have h18 := B.exit_eighteen hexit
  unfold tau at h18
  obtain ⟨pos, hl, _⟩ := B.exit_decrease hexit high
  have hcase : s = large pos ∨ s = large (!pos) := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 43)] at hs43
    rcases hs43 with rfl | rfl <;> cases pos <;> norm_num [large, Qval]
  rcases hcase with rfl | rfl
  · obtain ⟨a, y, hy, ho, hgap, hd'⟩ := B.extra_strip hexit high pos hl
    obtain ⟨x, hx, hlo, ha⟩ := R.follow_large pos hl hy ho hgap hd'
    rw [zero_projection pos (by linarith) hl]
    apply C.fold_cost_plain hx
    have bounds : 41 < |x| ∧ |x| < 51 := by
      rw [← face_abs pos]
      rcases ha with e | e
      · rw [← face_abs pos, face_add, face_large, abs_lt] at e
        rw [abs_of_pos (by linarith [C.r_lt] : 0 < face pos x)]
        constructor <;> linarith [C.r_lt]
      · unfold Outer at e
        rw [← face_abs pos, face_add, face_large] at e
        rcases lt_abs.mp e with j | j
        · exfalso; linarith [C.f_lt, (face_strip pos hx.2).bounds]
        · rw [abs_of_neg (by linarith [C.f_lt] : face pos x < 0)]
          constructor <;> linarith [C.f_lt]
    rw [C.phi_eq_min, le_min_iff]
    have g := abs_sub_abs_le_abs_sub x (-v)
    rw [abs_neg, sub_neg_eq_add, add_comm x v] at g
    constructor <;> linarith [abs_add_le v x, C.r_lt, C.f_lt]
  · by_cases hrec : R.TurnRecovers (large (!pos))
    · obtain ⟨y, hy, hctl⟩ := hrec
      have hb := C.main_budget hs.1
      have ha := C.accurate_end hs.1 (by simpa using (R.prefix_x hs).append hy) hctl hb.1 hb.2
      apply C.fold_cost_plain hy
      have bounds : 37 ≤ |y| ∧ |y| ≤ 53 := by
        rcases ha with e | e
        · have g := abs_sub_abs_le_abs_sub (large (!pos)) (-y)
          rw [abs_neg, sub_neg_eq_add] at g
          have g' := abs_sub_abs_le_abs_sub (-y) (large (!pos))
          rw [abs_neg, abs_sub_comm, sub_neg_eq_add] at g'
          constructor <;> linarith
        · have hlb := abs_le.mp e
          have hly := hy.2.bounds
          cases pos <;> norm_num [large, sgn, Qval, Hval] at hlb
          · rw [abs_of_pos (by linarith : 0 < y)]; constructor <;> linarith
          · rw [abs_of_neg (by linarith : y < 0)]; constructor <;> linarith
      rw [C.phi_eq_min, le_min_iff]
      have g := abs_sub_abs_le_abs_sub y (-v)
      rw [abs_neg, sub_neg_eq_add, add_comm y v] at g
      constructor <;> linarith [abs_add_le v y, C.r_lt, C.f_lt]
    · have hbit : projBit R.row (R.input (large (!pos))) = !pos := by
        cases pos
        · exact (R.failed_pos hs (by norm_num [large, Qval]) hrec).1
        · exact (R.failed_neg hs (by norm_num [large, Qval]) hrec).1
      have hxeq : R.x (large (!pos)) = R.input (large (!pos)) + R.row.step (!pos) := by
        rw [RowMark.x, projVal, hbit]
      have hleg := R.small_legal pos hl
      obtain ⟨y, hy⟩ := C.continue_strip R.hi hleg
      have ho := R.small_outer high hl (R.small_in pos hl) hy
      have hy_ub : face pos y < -88 + C.f := by
        unfold Outer at ho
        rw [← face_abs pos, face_add, face_small] at ho
        rcases lt_abs.mp ho with j | j <;> linarith [(face_strip pos hy.2).bounds, C.f_lt]
      have hphi_sy : 41 < C.Phi (large (!pos) + y) := by
        have hfl : face pos (large (!pos)) = 43 := by cases pos <;> norm_num [face, large, Qval]
        rw [C.phi_eq_min, ← face_abs pos, face_add, hfl, lt_min_iff]
        have hy_lo := (face_strip pos hy.2).bounds.1
        rw [abs_of_neg (by linarith [C.f_lt] : 43 + face pos y < 0)]
        constructor <;> linarith [C.f_add_r, C.f_lt]
      have hgap_xw : |R.x (large (!pos)) - (R.input (small pos) + R.row.step (!pos))| < Nval - 41 := by
        rw [hxeq, add_sub_add_right_eq_sub, abs_sub_comm]
        have hanti := (R.anti_exit high pos).2
        linarith
      rcases cut_follow (D := 41) R.hi (R.legal hs) hy hgap_xw with hroute | ⟨x, hx, hxy⟩
      · exfalso
        have hbr := C.fold_bridge (R.prefix_x hs).bridge hroute
        rw [hbit, ← hxeq, sub_self, abs_zero, zero_add] at hbr
        linarith
      · apply C.fold_cost_plain hx
        have hfl : face pos (large (!pos)) = 43 := by cases pos <;> norm_num [face, large, Qval]
        have hx_ub : face pos x < 51 + C.f := by
          rw [← face_abs_sub pos, abs_lt] at hxy
          linarith
        have hx_lo := (face_strip pos hx.2).bounds.1
        have halt := C.endpoint_alternative (by simpa using (R.prefix_x hs).append hx :
            Strip C.body (C.w + large (!pos)) x)
        rw [← face_abs pos, face_add, hfl] at halt
        have bounds : (43 - C.r < |x| ∧ |x| < 43 + C.r) ∨ (47 - C.f < |x| ∧ |x| < 51 + C.f) := by
          rw [← face_abs pos]
          rcases halt with hc | ho'
          · left
            rw [abs_lt] at hc
            rw [abs_of_neg (by linarith [C.r_lt] : face pos x < 0)]
            constructor <;> linarith
          · right
            rcases lt_abs.mp ho' with j | j
            · rw [abs_of_pos (by linarith [C.f_lt] : 0 < face pos x)]
              constructor <;> linarith
            · exfalso; linarith [C.f_lt]
        rw [C.phi_eq_min, le_min_iff]
        have g := abs_sub_abs_le_abs_sub x (-v)
        rw [abs_neg, sub_neg_eq_add, add_comm x v] at g
        rcases bounds with ⟨l, u⟩ | ⟨l, u⟩ <;>
          constructor <;> linarith [abs_add_le v x, C.r_lt, C.f_lt, C.f_add_r]

private theorem fold_ordinary_from (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t t' : ℝ} (ht : Mesh t) (hu : Mesh t') (hs : Mesh s)
    (hs_int : |s| ≤ 42 ∨ |s| = 43)
    (heq : |s - t| = Qval) (he : |t' - t| ≤ 4)
    (hn : |s-t'| = Qval+1 ∨ tau R.row ≤ 10)
    (hf : ∀ b, ¬ InStrip (R.x s - R.row.step b) →
      (∃ P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P + Q ≤ 2 * C.edgeBudget t t' ∧
        R.FoldBoundary2 t t' P Q) ∨
      Divided R t t' ∧ |t-t'| ≤ 2 ∧ Middle t t') (b : Bool) :
    B.FoldPair R.row.size t t' (R.x s - R.row.step b) := by
  have hr : Qval-4 ≤ rho (s-t) := by rw [rho_eq_abs heq.le, heq]; linarith
  have hr' : Qval-4 ≤ rho (s-t') := by
    rw [rho_eq_min (hs.1.dist hu.1), le_min_iff]
    exact ⟨by linarith [abs_sub_le s t' t], by linarith [abs_sub_le s t t', abs_sub_comm t' t]⟩
  have dir_t : 0 ≤ s*(s-t) := (fold_antipodes hs.1 ht.1 heq).2
  have dir' : 0 ≤ s*(s-t') := by
    rcases hs.1.cases with e | e
    · apply mul_nonneg (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
      rcases heq with h | h <;> linarith [abs_le.mp ht.1.2, abs_le.mp he]
    · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
      rcases heq with h | h <;> linarith [abs_le.mp ht.1.2, abs_le.mp he]
  have close : (Qval ≤ |s-t'| ∧ |s-t'| ≤ Qval+2) ∨ tau R.row ≤ 14 := by
    rcases hn with k|k
    · left; constructor <;> linarith
    exact .inr (by linarith)
  have ct := R.fold_true_cost hd (B.exit_eighteen hexit) hs ht hr (.inl (by constructor <;> linarith)) dir_t
  have cu := R.fold_true_cost hd (B.exit_eighteen hexit) hs hu hr' close dir'
  have ft := B.formal_far hexit ht b ct le_rfl
  have fu := B.formal_far hexit hu b cu le_rfl
  by_cases hx : InStrip (R.x s - R.row.step b)
  · rcases le_or_gt (tau R.row) 10 with h10 | h10
    · have pt := R.fold_true_price (P := 12) (by norm_num) hd hs ht
        ⟨10 + C.r, by linarith [C.r_pos], by linarith, by constructor <;> linarith [C.f_add_r]⟩ dir_t
      have hr'_lo : 41 ≤ |s - t'| ∧ |s - t'| ≤ 49 := by
        rw [rho_eq_min (hs.1.dist hu.1), le_min_iff] at hr'
        exact ⟨by linarith, by linarith⟩
      have pu := R.fold_true_price (P := 16) (by norm_num) hd hs hu
        ⟨10 + C.r, by linarith [C.r_pos], by linarith, by constructor <;> linarith [C.f_add_r]⟩ dir'
      exact B.equal_test2 (P := 12) (Q := 16) ft fu (by linarith [C.budget_ge]) (by linarith [C.budget_ge])
        (by linarith [(C.edgeBudget_bounds t t').1])
        (B.folded_post hexit ht b hx pt (by simp)) (B.folded_post hexit hu b hx pu (by simp))
    · have hst1 : |s - t'| = Qval + 1 := hn.resolve_right h10.not_ge
      have h2 : |t - t'| ≤ 2 := by
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at hst1
        rw [abs_le] at he ⊢
        rcases heq with a | a <;> rcases hst1 with c | c <;> constructor <;> linarith
      have htuned := B.exit_tuned hexit
      have pt := R.fold_true_price (P := tau R.row + 2) (by linarith [C.f_lt]) hd hs ht
        ⟨tau R.row + C.r, by linarith [C.r_pos], by linarith,
          by constructor <;> linarith [C.f_add_r]⟩ dir_t
      have pu := R.fold_true_price (P := tau R.row + 1) (by linarith [C.f_lt]) hd hs hu
        ⟨tau R.row + C.r, by linarith [C.r_pos], by linarith,
          by constructor <;> linarith [C.f_add_r]⟩ dir'
      by_cases hsum : (tau R.row + 2) + (tau R.row + 1) ≤ 2 * C.edgeBudget t t'
      · exact B.equal_test2 ft fu (by linarith [C.budget_ge, C.f_lt])
          (by linarith [C.budget_ge, C.f_lt]) hsum
          (B.folded_post hexit ht b hx pt (by simp)) (B.folded_post hexit hu b hx pu (by simp))
      · have hnc : ¬ C.CheapEdge t t' := by
          intro hc
          apply hsum
          rw [edgeBudget, ite_eq_left h2]
          split_ifs <;> linarith [C.f_lt]
        have h175 : 17.5 < tau R.row := by
          by_contra! hle
          apply hsum
          rw [edgeBudget, ite_eq_left h2]
          split_ifs <;> linarith
        have habs_t : |s| + |t| = Qval := (fold_antipodes hs.1 ht.1 heq).1
        have habs_u : |s| + |t'| = Qval + 1 := by
          rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at hst1
          rcases hs.1.cases with a | a <;> rcases hu.1.cases with c | c
          · rcases hst1 with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
          · rw [abs_of_pos (by linarith : 0 < s), abs_of_neg (by linarith : t' < 0)]
            rcases hst1 with e | e <;> linarith
          · rw [abs_of_neg (by linarith : s < 0), abs_of_pos (by linarith : 0 < t')]
            rcases hst1 with e | e <;> linarith
          · rcases hst1 with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
        have hlt3_or_gt42 : |s| < 4 ∨ 42 < |s| := by
          by_contra! hmid
          apply hnc
          left
          exact ⟨le_min (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
        rcases hlt3_or_gt42 with hsmall | hbig
        · have hs_ge3 : 3 ≤ |s| := by
            have := hu.1.2
            linarith
          have hs_le4 : |s| ≤ 4 := hsmall.le
          have cost_near (v : ℝ) (hv : 41 ≤ |v| ∧ |v| ≤ 43) (hop : s * v ≤ 0) :
              C.FoldCost (R.idx + 1) v (R.x s) 12 := by
            obtain ⟨y, hy⟩ := C.continue_strip R.hi (R.legal hs)
            apply C.fold_cost_plain hy
            have halt := C.endpoint_alternative (by simpa using (R.prefix_x hs).append hy :
                Strip C.body (C.w + s) y)
            have hby := hy.2.bounds
            rw [C.phi_eq_min, le_min_iff]
            rcases halt with hc | ho
            · have hys : |y| < 4 + C.r := by
                have g := abs_sub_abs_le_abs_sub y (-s)
                rw [abs_neg, sub_neg_eq_add, add_comm] at g
                linarith
              have g := abs_sub_abs_le_abs_sub v (-y)
              rw [abs_neg, sub_neg_eq_add] at g
              constructor <;> linarith [abs_add_le v y, C.r_lt, C.f_lt]
            · rcases hs.1.cases with hsp | hsn
              · have hvn : v < 0 := by
                  rcases lt_or_gt_of_ne (show v ≠ 0 by intro h0; subst h0; norm_num at hv) with h | h
                  · exact h
                  · exfalso; nlinarith [hsp.1]
                rw [abs_of_neg hvn] at hv
                rw [abs_of_pos (by linarith)] at hs_le4
                have hy_pos : 86 - C.f < y := by
                  rcases lt_abs.mp ho with j | j <;> linarith [C.f_lt]
                rw [abs_of_pos (by linarith [C.f_lt] : 0 < v + y)]
                constructor <;> linarith [C.f_lt, C.r_lt, C.f_add_r]
              · have hvp : 0 < v := by
                  rcases lt_or_gt_of_ne (show v ≠ 0 by intro h0; subst h0; norm_num at hv) with h | h
                  · exfalso; nlinarith [hsn.2]
                  · exact h
                rw [abs_of_pos hvp] at hv
                rw [abs_of_neg (by linarith)] at hs_le4
                have hy_neg : y < -86 + C.f := by
                  rcases lt_abs.mp ho with j | j <;> linarith [C.f_lt]
                rw [abs_of_neg (by linarith [C.f_lt] : v + y < 0)]
                constructor <;> linarith [C.f_lt, C.r_lt, C.f_add_r]
          have hst_opp : s * t ≤ 0 := by
            rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
            rcases hs.1.cases with a | a <;> rcases ht.1.cases with c | c
            · exfalso; rcases heq with e | e <;> linarith
            · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            · exfalso; rcases heq with e | e <;> linarith
          have hsu_opp : s * t' ≤ 0 := by
            rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at hst1
            rcases hs.1.cases with a | a <;> rcases hu.1.cases with c | c
            · exfalso; rcases hst1 with e | e <;> linarith
            · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            · exfalso; rcases hst1 with e | e <;> linarith
          exact B.equal_test2 (P := 12) (Q := 12) ft fu (by linarith [C.budget_ge]) (by linarith [C.budget_ge])
            (by linarith [(C.edgeBudget_bounds t t').1])
            (B.folded_post hexit ht b hx (cost_near t ⟨by linarith, by linarith [ht.1.2]⟩ hst_opp) (by simp))
            (B.folded_post hexit hu b hx (cost_near t' ⟨by linarith, by linarith [hu.1.2]⟩ hsu_opp) (by simp))
        · have hs_eq43 : |s| = 43 := hs_int.resolve_left (by linarith)
          exact B.equal_test2 (P := 13) (Q := 13) ft fu (by linarith [C.budget_ge]) (by linarith [C.budget_ge])
            (by linarith [(C.edgeBudget_bounds t t').1])
            (B.folded_post hexit ht b hx (B.large_small_price hexit (by linarith) hs hs_eq43 (by linarith)) (by simp))
            (B.folded_post hexit hu b hx (B.large_small_price hexit (by linarith) hs hs_eq43 (by linarith)) (by simp))
  · rcases hf b hx with ⟨P, Q, hp, hq, hpq, y, hy, nearP, nearQ, cty, cuy⟩ | ⟨⟨v, P1, Q1, P2, Q2, hv, mid, hp1, hq1, hpq1, hp2, hq2, hpq2, h, g⟩, h2, mm⟩
    case inr =>
      have top : Hval-25 ≤ |R.x s-R.row.step b| := by unfold InStrip at hx; linarith
      exact ⟨ft, fu, .inr ⟨v, hv, mid, h2, mm, B.flat_pre2 hexit ht hv hp1 hq1 hpq1 h,
        B.flat_pre2 hexit hu hv hp2 hq2 (by rw [abs_sub_comm]; exact hpq2) g,
        sub_eq_zero.mp (fold_const (B.fold_z_mem hu) (B.fold_z_mem ht) top
          (by linarith [hFormal_min R.row.size]) (by linarith [hFormal_min R.row.size]))⟩⟩
    exact B.folded_replace ht hu ft fu hx hp hq hpq nearP nearQ (B.folded_pre hexit ht hy cty)
      (B.folded_pre hexit hu hy cuy)

private theorem long_boundary (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (ht : |t| ≤ 3) (hu : |u| ≤ 3)
    (hs : |s| = Qval - 2) (high : 9 < tau R.row) (lo1 : |R.input s| < tau R.row) (lo2 : |R.input s| ≤ 15) :
    R.FoldBoundary t u 12 := by
  have hh : Hval + 8 < R.row.size := by unfold tau at high; linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease8 (R := R) hexit hh
  have ne : s ≠ large pos := by
    intro eq
    rw [eq] at lo1
    have g := R.abs_excGap pos
    have e : |R.input (small pos)| ≤ Hval := R.mem (small_mesh pos)
    unfold tau at lo1
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)), le_abs_self (R.excGap pos)]
  have hh' : s = large (!pos) := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval - 2)] at hs
    rcases hs with rfl | rfl <;> cases pos <;> norm_num [large, Qval] at ne <;> norm_num [large, Qval]
  rw [hh'] at lo1 lo2
  have sm' : |R.input (small pos)| < R.row.size - Qval + 23 := by
    have h := C.opposite_bridge R.hi C.main_valid (R.controlled (large_mesh (!pos))) (R.controlled (small_mesh pos))
      (C.main_budget (small_mesh pos).1) (C.main_budget (large_mesh (!pos)).1)
      (by cases pos <;> norm_num [small, large, Qval])
    rw [show rho (small pos - large (!pos)) = Qval by simpa using large_opposite (!pos),
      abs_sub_comm (R.input (large (!pos)))] at h
    change Qval - (6 + 2) < |(|R.input (small pos) - R.input (large (!pos))| - R.row.size)| at h
    have x := abs_sub_le (R.input (small pos)) (R.input (large (!pos))) 0
    rw [sub_zero, sub_zero] at x
    have z := abs_sub (R.input (small pos)) (R.input (large (!pos)))
    rcases lt_abs.mp h with v | v <;> linarith [show |R.input (small pos)| ≤ Hval from R.mem (small_mesh pos)]
  have src : ∃ a y, C.Suffix (R.idx + 1) a y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - a| ≤ R.row.size := by
    rcases B.alternative8 hexit hh (!pos) with h | h
    · exfalso
      unfold tau at lo1
      linarith [le_abs_self (R.excGap (!pos)), R.abs_excGap (!pos),
        abs_sub (R.input (small (!pos))) (R.input (large (!pos))),
        show |R.input (small (!pos))| ≤ Hval from R.mem (small_mesh (!pos))]
    exact R.extra_tracked8 hh pos hl h.1 (B.ent_inc _ h.2.2).1
  obtain ⟨a, y, hy, ho, hgap⟩ := src
  have hd' : R.row.size < Nval - Qval := by linarith [R.d_upper]
  have low : R.row.size + Qval - 10 < R.excGap pos := by
    by_contra! h
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hgap hd'
  have near : Hval - Qval + 12 ≤ |R.input (large pos)| := by
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),
      le_abs_self (R.excGap pos), R.abs_excGap pos]
  obtain ⟨x, hx, hlo, ha⟩ := R.follow_large pos hl hy ho hgap hd'
  have cost (v : ℝ) (he : |v| ≤ 3) : C.FoldCost R.idx v (R.input (large pos)) 12 := by
    apply C.fold_cost_prepend R.hi (R.mem (large_mesh pos)) pos
    apply C.fold_cost_plain hx
    have hx' := hx.2.bounds
    have z := abs_le.mp he
    rw [C.phi_eq_min, le_min_iff]
    rcases ha with ha | ha
    · rw [abs_lt] at ha
      cases pos
      · simp only [large, Bool.false_eq_true, ite_false] at ha
        rw [abs_of_pos (show 0 < v + x by linarith [C.r_lt])]
        constructor <;> linarith [C.f_lt, C.r_lt]
      simp only [large, ite_true] at ha
      rw [abs_of_neg (show v + x < 0 by linarith [C.r_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    unfold Outer at ha
    cases pos
    · simp only [face, large, Bool.false_eq_true, ite_false] at ha hlo
      rcases lt_abs.mp ha with h | h
      · exfalso; linarith [C.f_lt]
      rw [abs_of_neg (show v + x < 0 by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    simp only [face, large, ite_true] at ha hlo
    rcases lt_abs.mp ha with h | h
    · rw [abs_of_pos (show 0 < v + x by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    exfalso; linarith [C.f_lt]
  exact ⟨_, R.mem (large_mesh pos), near, cost t ht, cost u hu⟩

private theorem extreme_outside_follow (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t u : ℝ} (hs : Mesh s) (ht : |t| ≤ 3) (hu : |u| ≤ 3)
    (hs43 : |s| = 43) (h175 : 17.5 < tau R.row) (h15 : 15 < |R.input s|)
    (c : Bool) (ho : ¬ InStrip (R.x s - R.row.step c))
    (hsame : (0 < s ∧ decide (R.input s ≤ 0) = true) ∨ (s < 0 ∧ decide (R.input s ≤ 0) = false)) :
    R.FoldBoundary t u 16 := by
  have high : Hval + 16 < R.row.size := by unfold tau at h175; linarith
  have h18 := B.exit_eighteen hexit
  obtain ⟨pos, hl, _⟩ := B.exit_decrease hexit high
  have hp' := (fold_proj_geometry C R.row hd (R.controlled hs).path.2 c ho).1
  have ne_pos : s ≠ large pos := by
    intro eq
    rw [eq] at hp'
    obtain ⟨a, y, hy, ho', hgap, hd'⟩ := B.extra_strip hexit high pos hl
    have low : R.row.size + Qval - 10 < R.excGap pos := by
      by_contra! h
      exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho' hgap hd'
    have hsm : |R.input (small pos)| ≤ Hval := R.mem (small_mesh pos)
    unfold tau at hp' h18
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)), le_abs_self (R.excGap pos),
      R.abs_excGap pos]
  have hs_eq : s = large (!pos) := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 43)] at hs43
    rcases hs43 with rfl | rfl <;> cases pos <;> norm_num [large, Qval] at ne_pos <;> norm_num [large, Qval]
  let b := decide (R.input s ≤ 0)
  have hb_eq : b = !pos := by
    unfold b
    rcases hsame with ⟨hsp, hbt⟩ | ⟨hsn, hbf⟩
    · rw [hbt]
      cases pos
      · rfl
      · exfalso; rw [hs_eq] at hsp; norm_num [large, Qval] at hsp
    · rw [hbf]
      cases pos
      · exfalso; rw [hs_eq] at hsn; norm_num [large, Qval] at hsn
      · rfl
  let z := foldOut R.row (!pos)
  have hdist : |R.input s + R.row.step (!pos) - z| < 3 := by
    have hd_le : |R.input s + R.row.step b - foldOut R.row b| ≤ tau R.row - |R.input s| := by
      change |R.input s| ≤ R.row.u + R.row.v - Hval at hp'
      rw [abs_le] at hp' ⊢
      unfold b tau Row.size
      by_cases h : R.input s ≤ 0
      · simp only [decide_eq_true h, foldOut, foldEdge, ite_true, Bool.not_true, Row.step_down, Row.step_up]
        rw [abs_of_nonpos h]; constructor <;> linarith
      simp only [decide_eq_false h, foldOut, foldEdge, Bool.false_eq_true, ite_false, Bool.not_false, Row.step_down, Row.step_up]
      rw [abs_of_pos (lt_of_not_ge h)]; constructor <;> linarith
    rw [hb_eq] at hd_le
    linarith
  have hleg := R.small_legal pos hl
  obtain ⟨y, hy⟩ := C.continue_strip R.hi hleg
  have hoy := R.small_outer high hl (R.small_in pos hl) hy
  have hy_ub : face pos y < -88 + C.f := by
    unfold Outer at hoy
    rw [← face_abs pos, face_add, face_small] at hoy
    rcases lt_abs.mp hoy with j | j <;> linarith [(face_strip pos hy.2).bounds, C.f_lt]
  have hfl : face pos s = 43 := by rw [hs_eq]; cases pos <;> norm_num [face, large, Qval]
  have hphi_sy : 41 < C.Phi (s + y) := by
    rw [C.phi_eq_min, ← face_abs pos, face_add, hfl, lt_min_iff]
    have hy_lo := (face_strip pos hy.2).bounds.1
    rw [abs_of_neg (by linarith [C.f_lt] : 43 + face pos y < 0)]
    constructor <;> linarith [C.f_add_r, C.f_lt]
  have hgap_zw : |z - (R.input (small pos) + R.row.step (!pos))| < Nval - 38 := by
    have htri := abs_sub_le z (R.input s + R.row.step (!pos)) (R.input (small pos) + R.row.step (!pos))
    rw [abs_sub_comm z (R.input s + R.row.step (!pos)), add_sub_add_right_eq_sub] at htri
    have hanti := (R.anti_exit high pos).2
    rw [← hs_eq, abs_sub_comm] at hanti
    unfold tau at h18
    linarith
  rcases cut_follow (D := 38) R.hi (R.fold_out_mem hd (!pos)) hy hgap_zw with hroute | ⟨x, hx, hxy⟩
  · exfalso
    have hbr := C.fold_bridge (C.bridge_step R.hi (R.controlled hs).path (!pos)) hroute
    linarith
  · have hsp := (C.splice (C.bridge_step R.hi (R.controlled hs).path (!pos)) hx).trans hdist
    rw [C.phi_eq_min, ← face_abs pos, face_add, hfl, min_lt_iff] at hsp
    have hx_ub : face pos x < 54 + C.f := by
      rw [← face_abs_sub pos, abs_lt] at hxy
      linarith
    have hx_lo := (face_strip pos hx.2).bounds.1
    have bounds : (38 < |x| ∧ |x| < 48) ∨ (44 - C.f < |x| ∧ |x| < 54 + C.f) := by
      rw [← face_abs pos]
      rcases hsp with h1 | h2
      · left
        have hlt : |43 + face pos x| < 3 + C.r := by linarith
        rw [abs_lt] at hlt
        rw [abs_of_neg (by linarith [C.r_lt] : face pos x < 0)]
        constructor <;> linarith [C.r_lt]
      · right
        have hgt : 87 - C.f < |43 + face pos x| := by linarith
        rcases lt_abs.mp hgt with j | j
        · rw [abs_of_pos (by linarith [C.f_lt] : 0 < face pos x)]
          constructor <;> linarith
        · exfalso; linarith [C.f_lt]
    have cost (v : ℝ) (hv : |v| ≤ 3) : C.FoldCost R.idx v (foldEdge (!pos)) 16 := by
      apply C.fold_cost_prepend R.hi (fold_edge_mem (!pos)).1 (!(!pos))
      apply C.fold_cost_plain hx
      rw [C.phi_eq_min, le_min_iff]
      have g := abs_sub_abs_le_abs_sub x (-v)
      rw [abs_neg, sub_neg_eq_add, add_comm x v] at g
      rcases bounds with ⟨l, u⟩ | ⟨l, u⟩ <;>
        constructor <;> linarith [abs_add_le v x, C.r_lt, C.f_lt, C.f_add_r]
    exact ⟨foldEdge (!pos), (fold_edge_mem (!pos)).1, by linarith [(fold_edge_mem (!pos)).2],
      cost t ht, cost u hu⟩


private def centralRisk (C : TwoRefContext) (x : ℝ) : Prop :=
  (-20 < x ∧ x < -16 - C.r) ∨ (70 - C.f < x ∧ x < 74 - C.f)

private def reverseRisk (_C : TwoRefContext) (x : ℝ) : Prop :=
  -72 ≤ x ∧ x < -69

private def upperRisk (_C : TwoRefContext) (x : ℝ) : Prop :=
  108 < x ∧ x < 111

private def away (R : C.RowMark) (pos b : Bool) (S : ℝ) (risk : TwoRefContext → ℝ → Prop) : Prop :=
  ∀ y : ℝ, C.Suffix (R.idx + 1) (foldOut R.row b) y → ¬ risk C (S + face pos y)

private theorem central_witness (S : ℝ) (mag : 7 ≤ S ∧ S ≤ 38) :
    ∃ a : ℝ, Label a ∧ 25 ≤ S - a ∧ S - a ≤ 29 := by
  by_cases h : S ≤ 27
  · exact ⟨S - 29, by unfold Label; rw [abs_of_nonpos (by linarith : S - 29 ≤ 0)]; constructor <;> linarith,
      by linarith, by linarith⟩
  exact ⟨S - 25, by unfold Label; rw [abs_of_nonneg (by linarith : 0 ≤ S - 25)]; constructor <;> linarith,
    by linarith, by linarith⟩

private theorem twin_price (R : C.RowMark) (hi : 16 < tau R.row ∧ tau R.row ≤ 18)
    {a yp ym : ℝ} (ha : Mesh a)
    (hp : C.Suffix (R.idx + 1) (foldOut R.row true) yp)
    (hm : C.Suffix (R.idx + 1) (foldOut R.row false) ym)
    (e : 37 ≤ C.Phi (a + yp)) (f : 37 ≤ C.Phi (a + ym)) : False := by
  have p := (R.controlled ha).path
  have ap := e.trans_lt (C.splice (C.bridge_step R.hi p true) hp)
  have bp := e.trans_lt (C.splice (C.bridge_step R.hi p false) hp)
  have am := f.trans_lt (C.splice (C.bridge_step R.hi p true) hm)
  have bm := f.trans_lt (C.splice (C.bridge_step R.hi p false) hm)
  change 37 < |R.input a + R.row.step true - foldOut R.row true| at ap
  change 37 < |R.input a + R.row.step false - foldOut R.row true| at bp
  change 37 < |R.input a + R.row.step true - foldOut R.row false| at am
  change 37 < |R.input a + R.row.step false - foldOut R.row false| at bm
  have mem := p.2.bounds
  simp only [foldOut, foldEdge, Row.step_up, Row.step_down, ite_true, ite_false,
    Bool.false_eq_true, Bool.not_true, Bool.not_false] at ap bp am bm
  have u := hi.2
  unfold tau Row.size at u hi
  rcases lt_abs.mp ap with h | h <;> rcases lt_abs.mp bp with g | g <;>
    rcases lt_abs.mp am with i | i <;> rcases lt_abs.mp bm with j | j <;> linarith

private theorem face_mesh (pos : Bool) {a : ℝ} (h : Label a) : Mesh (face pos a) := by
  refine ⟨?_, trivial⟩
  rw [Label, face_abs]
  exact h

private theorem face_twice (pos : Bool) (a : ℝ) : face pos (face pos a) = a := by
  cases pos <;> simp [face]

private theorem prices (R : C.RowMark) (pos : Bool) (S : ℝ) (mag : 7 ≤ S ∧ S ≤ 38)
    (hi : 16 < tau R.row ∧ tau R.row ≤ 18) :
    (away R pos true S centralRisk ∨ away R pos false S centralRisk) ∧
    (away R pos true S reverseRisk ∨ away R pos false S reverseRisk) := by
  constructor
  · obtain ⟨a, h, l, u⟩ := central_witness S mag
    have cost (y : ℝ) (e : centralRisk C (S + face pos y)) : 37 ≤ C.Phi (face pos a + y) := by
      rw [C.phi_eq_min, ← face_abs pos, face_add, face_twice, le_min_iff]
      rcases e with e | e
      · rw [abs_of_neg (by linarith [C.r_pos] : a + face pos y < 0)]
        constructor <;> linarith [C.f_lt, C.r_lt]
      rw [abs_of_pos (by linarith [C.f_lt] : 0 < a + face pos y)]
      constructor <;> linarith [C.f_lt, C.r_lt, C.f_add_r]
    by_contra! no
    unfold away at no
    push Not at no
    obtain ⟨⟨p, hp, rp⟩, ⟨m, hm, rm⟩⟩ := no
    exact twin_price R hi (face_mesh pos h) hp hm (cost p rp) (cost m rm)
  let a := min 43 (S + 26)
  have mem : Label a := by
    unfold a Label; simp only [min_def]; split <;>
      rw [abs_of_nonneg (by linarith)] <;> constructor <;> linarith
  have cost (y : ℝ) (hy : InStrip y) (e : reverseRisk C (S + face pos y)) :
      37 ≤ C.Phi (face pos a + y) := by
    rw [C.phi_eq_min, ← face_abs pos, face_add, face_twice, le_min_iff]
    have strip := (face_strip pos hy).bounds
    unfold reverseRisk at e
    unfold a
    rcases le_total 43 (S + 26) with k | k
    · rw [min_eq_left k, abs_of_neg (by linarith [C.f_lt] : 43 + face pos y < 0)]
      constructor <;> linarith [C.f_lt, C.r_lt]
    rw [min_eq_right k, abs_of_neg (by linarith [C.f_lt] : S + 26 + face pos y < 0)]
    constructor <;> linarith [C.f_lt, C.r_lt]
  by_contra! no
  unfold away at no
  push Not at no
  obtain ⟨⟨p, hp, rp⟩, ⟨m, hm, rm⟩⟩ := no
  exact twin_price R hi (face_mesh pos mem) hp hm (cost p hp.2 rp) (cost m hm.2 rm)

private theorem high_prices (R : C.RowMark) (pos : Bool) (S : ℝ) (mag : 7 ≤ S ∧ S ≤ 38)
    (hi : 16 < tau R.row ∧ tau R.row ≤ 18) :
    away R pos true S upperRisk ∨ away R pos false S upperRisk := by
  let a := max (-43) (S - 62)
  have mem : Label a := by
    unfold a Label; simp only [max_def]; split <;>
      rw [abs_of_nonpos (by linarith)] <;> constructor <;> linarith
  have cost (y : ℝ) (hy : InStrip y) (e : upperRisk C (S + face pos y)) :
      37 ≤ C.Phi (face pos a + y) := by
    rw [C.phi_eq_min, ← face_abs pos, face_add, face_twice, le_min_iff]
    have strip := (face_strip pos hy).bounds
    unfold upperRisk at e
    unfold a
    rcases le_total (-43) (S - 62) with k | k
    · rw [max_eq_right k, abs_of_pos (by linarith [C.f_lt] : 0 < S - 62 + face pos y)]
      constructor <;> linarith [C.f_lt, C.r_lt]
    rw [max_eq_left k, abs_of_pos (by linarith [C.f_lt] : 0 < -43 + face pos y)]
    constructor <;> linarith [C.f_lt, C.r_lt]
  by_contra! no
  unfold away at no
  push Not at no
  obtain ⟨⟨p, hp, rp⟩, ⟨m, hm, rm⟩⟩ := no
  exact twin_price R hi (face_mesh pos mem) hp hm (cost p hp.2 rp) (cost m hm.2 rm)

private def awayEnds (R : C.RowMark) (pos b : Bool) (S : ℝ) : Prop :=
  away R pos b S reverseRisk ∧ away R pos b S upperRisk

private def displacement (R : C.RowMark) (s : ℝ) (b : Bool) :=
  |R.input s + R.row.step b - foldOut R.row b|

private theorem displacement_band (R : C.RowMark) {s D0 : ℝ}
    (hD0 : C.trialBudget - 4 ≤ D0) (p : |R.input s| < tau R.row - D0)
    (tuned : tau R.row ≤ 17 + C.f / 2) (_twice : tau R.row ≤ 16 + 2 * C.f) (b : Bool) :
    D0 < displacement R s b ∧ displacement R s b < 2 * tau R.row - D0 ∧
    displacement R s b < 20 - C.r ∧ displacement R s b < 21 - C.f ∧
    (if b then foldOut R.row b ≤ R.input s + R.row.step b else
      R.input s + R.row.step b ≤ foldOut R.row b) ∧
    displacement R s b + displacement R s (!b) = 2 * tau R.row := by
  have hD0_tight : (C.f ≤ 5 / 3 ∧ 16.5 ≤ D0) ∨ (5 / 3 < C.f ∧ 16 + C.f / 2 ≤ D0) := by
    by_cases hf : C.f ≤ 5 / 3
    · left; refine ⟨hf, ?_⟩
      have : C.trialBudget = 41 / 2 := by unfold trialBudget threshold; rw [ite_eq_left hf]
      linarith
    · right; refine ⟨lt_of_not_ge hf, ?_⟩
      have : C.trialBudget = 21 - C.r / 2 := by unfold trialBudget threshold; rw [ite_eq_right hf]; ring
      linarith [C.f_add_r]
  unfold displacement
  rw [abs_lt] at p
  unfold tau Row.size at p tuned ⊢
  have f := C.f_lt
  have eq := C.f_add_r
  cases b <;>
    simp only [foldOut, foldEdge, Row.step_up, Row.step_down, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]
  · rw [abs_of_neg (by rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith : R.input s + -R.row.u - (-Hval + R.row.v) < 0),
        abs_of_pos (by rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith : 0 < R.input s + R.row.v - (Hval + -R.row.u))]
    rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [abs_of_neg (by rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith : R.input s + -R.row.u - (-Hval + R.row.v) < 0),
        abs_of_pos (by rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith : 0 < R.input s + R.row.v - (Hval + -R.row.u))]
    rcases hD0_tight with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem fold_ref_near20 {R : C.RowMark} (hd : k R.row ≤ 20) (b : Bool)
    (hg : Nval - 20 < C.gap (R.idx + 1) t (foldOut R.row b)) :
    Hval - 20 ≤ |C.own t R.idx| := by
  rw [gap, C.ref_step t R.hi, abs_sub_comm] at hg
  change Nval - 20 < |C.own t R.idx + R.row.step (C.refBit t R.idx R.hi) - foldOut R.row b| at hg
  have hs : |R.row.u + R.row.v - Hval| ≤ 20 := hd
  rw [abs_le] at hs
  have hp := ((C.own t).mem R.idx R.hi.le).bounds
  have hu := R.row.hu
  have hv := R.row.hv
  cases b <;> cases hc : C.refBit t R.idx R.hi <;>
    simp only [hc, foldOut, foldEdge, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Row.step_down, Row.step_up] at hg <;>
    rcases lt_abs.mp hg with hg | hg <;>
    first | linarith | linarith [le_abs_self (C.own t R.idx)] | linarith [neg_le_abs (C.own t R.idx)]

private theorem interval_price_asym (C : TwoRefContext) {x a d P M : ℝ}
    (d0 : 0 ≤ d) (d1 : d ≤ 1) (ha_r : a + C.r < 20) (_ha_f : a < 20)
    (hhi : x ≤ 90 + M)
    (step : |x| - C.r < a ∨ Hval - C.f - |x| < a)
    (h1 : a + 2 * C.r - d ≤ P)
    (h2 : (a + 2 + d ≤ P) ∨ (18 + d ≤ P ∧ ¬ centralRisk C x))
    (h3 : M + C.f - d ≤ P)
    (hneg : (-90 + C.f + a ≤ x) ∨ (-72 ≤ x ∧ a + C.f < 21 ∧ ¬ reverseRisk C x)) :
    Qval - P ≤ min (|x - 45 - d| - C.r) (Hval - C.f - |x - 45 - d|) := by
  have eq := C.f_add_r
  have fp := C.f_pos
  have fl := C.f_lt
  rw [le_min_iff]
  rcases step with m | m
  · have xb : -a - C.r < x ∧ x < a + C.r := by
      constructor <;> linarith [neg_le_abs x, le_abs_self x]
    rw [abs_of_neg (by linarith : x - 45 - d < 0)]
    refine ⟨by linarith, ?_⟩
    rcases h2 with h2 | ⟨h18, hnc⟩
    · linarith
    · have xlo : -16 - C.r ≤ x := by
        by_contra! hlt
        exact hnc (.inl ⟨by linarith, hlt⟩)
      linarith
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at m
    rw [abs_of_pos (by linarith : 0 < x - 45 - d)]
    refine ⟨?_, by linarith⟩
    rcases h2 with h2 | ⟨h18, hnc⟩
    · linarith
    · have xlo : 74 - C.f ≤ x := by
        by_contra! hlt
        exact hnc (.inr ⟨by linarith, hlt⟩)
      linarith
  · rw [abs_of_nonpos hx0] at m
    rcases hneg with hlow | ⟨h72, haf, hnr⟩
    · exfalso; linarith
    · exfalso; exact hnr ⟨h72, by linarith⟩

private theorem cover_ends (R : C.RowMark) (pos b : Bool) {s t u S l h : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2) (twice : tau R.row ≤ 16 + 2 * C.f)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 7 ≤ S ∧ S ≤ 38) {D0 : ℝ} (hD0 : C.trialBudget - 4 ≤ D0) (p : |R.input s| < tau R.row - D0)
    (es : face pos s = S) (et : face pos t = S - 45 - l) (eu : face pos u = S - 45 - h)
    (hl : 0 ≤ l) (hh : h ≤ 1) (elh : l ≤ h)
    (hAE : awayEnds R pos b S) :
    let a := displacement R s b
    R.FoldBoundary2 t u (max (a + 2 * C.r - l) (max (a + 2 + l) (18 + C.f - l)))
      (max (a + 2 * C.r - h) (max (a + 2 + h) (18 + C.f - h))) := by
  intro a
  have hb := displacement_band R hD0 p tuned twice b
  have f := C.f_lt
  have g := C.f_add_r
  have hz := R.fold_out_mem hd b
  have es' : |s| = S := by rw [← face_abs pos, es, abs_of_pos (by linarith : 0 < S)]
  let Pt := max (a + 2 * C.r - l) (max (a + 2 + l) (18 + C.f - l))
  let Pu := max (a + 2 * C.r - h) (max (a + 2 + h) (18 + C.f - h))
  have finish (c : C.FoldCost (R.idx + 1) t (foldOut R.row b) Pt)
      (c' : C.FoldCost (R.idx + 1) u (foldOut R.row b) Pu) : R.FoldBoundary2 t u Pt Pu :=
    ⟨_, (fold_edge_mem b).1, by
        have hPt : Pt ≤ 25 := by
          unfold Pt; exact max_le (by linarith [hb.2.2.1, C.r_lt])
            (max_le (by linarith [hb.2.2.1, C.r_pos]) (by linarith))
        linarith [(fold_edge_mem b).2],
      by
        have hPu : Pu ≤ 25 := by
          unfold Pu; exact max_le (by linarith [hb.2.2.1, C.r_lt])
            (max_le (by linarith [hb.2.2.1, C.r_pos]) (by linarith))
        linarith [(fold_edge_mem b).2],
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c,
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c'⟩
  have pay (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row b) y)
      (low : -72 ≤ S + face pos y) (high : S + face pos y ≤ 108) :
      R.FoldBoundary2 t u Pt Pu := by
    have m := C.splice (C.bridge_step R.hi (R.controlled hs).path b) hy
    change C.Phi (s + y) < a at m
    rw [C.phi_eq_min, ← face_abs pos, face_add, es, min_lt_iff] at m
    have end_c {v d Pv : ℝ} (ev : face pos v = S - 45 - d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
        (h1 : a + 2 * C.r - d ≤ Pv) (h2 : a + 2 + d ≤ Pv) (h3 : 18 + C.f - d ≤ Pv) :
        C.FoldCost (R.idx + 1) v (foldOut R.row b) Pv := by
      apply C.fold_cost_plain hy
      rw [C.phi_eq_min, ← face_abs pos, face_add, ev,
        show S - 45 - d + face pos y = S + face pos y - 45 - d by ring]
      exact interval_price_asym C (M := 18) hd0 hd1 (by linarith [hb.2.2.1])
        (by linarith [hb.2.2.1, C.r_pos]) (by linarith) m h1 (.inl h2) h3
        (.inr ⟨low, by linarith [hb.2.2.2.1], hAE.1 y hy⟩)
    exact finish
      (end_c et hl (by linarith) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))
      (end_c eu (by linarith) hh (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))
  rcases le_total 18 S with z | z
  · let M := max 18 (max (a + C.f) (tau R.row + C.r))
    have hm1 : 18 ≤ M := le_max_left _ _
    have hm2 : a + C.f ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hm3 : tau R.row + C.r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hm_ub : M < 21 := by
      unfold M
      exact max_lt (by norm_num) (max_lt (by linarith [hb.2.2.2.1]) (by linarith [C.f_pos]))
    have as_b := C.A_bounds s
    have hp := (R.controlled hs).path
    have finish' (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row b) y)
        (hc : C.gap C.n s y ≤ Nval - (|s| + C.A s - M)) : R.FoldBoundary2 t u Pt Pu := by
      apply pay y hy (by linarith [(face_strip pos hy.2).bounds])
      have hi : S + face pos y ≤ 90 + M := by
        rw [gap, abs_le, es'] at hc
        cases pos
        · simp only [face, Bool.false_eq_true, ite_false] at es ⊢
          simp only [own, A, ite_eq_left (show 0 < s by linarith)] at hc
          linarith
        simp only [face, ite_true] at es ⊢
        simp only [own, A, ite_eq_right (show ¬ 0 < s by linarith)] at hc
        linarith
      by_contra! hgt
      exact hAE.2 y hy ⟨hgt, by linarith⟩
    rcases C.fold_walk R.hi s hz (K := |s| + C.A s - M) (by linarith [hb.1, C.budget_ge, C.f_pos]) with
      hm | ⟨y, hy, hu'⟩ | ⟨hg, hw, y, hy, hu'⟩
    · have e := C.fold_bridge (C.bridge_step R.hi hp b) hm
      change C.Phi (s + C.own s C.n) < a + (|s| + C.A s - M) at e
      rw [C.phi_eq_min, C.own_end hs.1, min_lt_iff] at e
      rcases e with e | e <;> exfalso <;> linarith
    · exact finish' y hy hu'
    have hown : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
    have hgap : C.gap R.idx s (R.input s) ≤ Hval + 20 :=
      (abs_sub _ _).trans (by linarith [C.budget_ge])
    have band : -20 ≤ tau R.row ∧ tau R.row ≤ 44 := by
      have e := abs_le.mp hd
      constructor <;> linarith
    have ea20 : |R.input s + R.row.step b - foldOut R.row b| ≤ 20 := by
      change a ≤ 20; linarith [hb.2.2.1, C.r_pos]
    exact finish' y hy (C.fold_translated_sharp (M := M) (by linarith) R.hi hs.1 hp b hz band
      (by unfold tau at hm3; linarith) ea20 hb.2.2.2.2.1
      (show C.gap R.idx s (R.input s) + a ≤ Nval - (|s| + C.A s - M) by linarith [hb.2.2.1, C.r_pos])
      hg hw hu')
  · let K := 18 + C.A t - S
    have at' := C.A_bounds t
    have hk : 0 ≤ K ∧ K ≤ 20 := by unfold K; constructor <;> linarith
    have same : C.own u = C.own t ∧ C.A u = C.A t := by
      unfold own A
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at et eu
        simp only [ite_eq_right (show ¬ 0 < t by linarith), ite_eq_right (show ¬ 0 < u by linarith), and_self]
      simp only [face, ite_true] at et eu
      simp only [ite_eq_left (show 0 < t by linarith), ite_eq_left (show 0 < u by linarith), and_self]
    have price {v d Pv : ℝ} (hv : Mesh v) (ev : face pos v = S - 45 - d)
        (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h3 : 18 + C.f - d ≤ Pv) (h18 : 18 ≤ Pv) (eqA : C.A v = C.A t) :
        Qval - Pv + K ≤ C.Phi (v + C.own v C.n) := by
      rw [C.phi_eq_min, C.own_end hv.1, ← face_abs pos, ev, abs_of_neg (by linarith : S - 45 - d < 0),
        eqA, le_min_iff]
      unfold K
      constructor <;> linarith
    have hPt18 : 18 ≤ Pt := by
      have : a + 2 + l ≤ Pt := (le_max_left _ _).trans (le_max_right _ _)
      linarith [hb.1, C.budget_ge]
    have hPu18 : 18 ≤ Pu := by
      have : a + 2 + h ≤ Pu := (le_max_left _ _).trans (le_max_right _ _)
      linarith [hb.1, C.budget_ge]
    have pt := price ht et hl (by linarith) ((le_max_right _ _).trans (le_max_right _ _)) hPt18 rfl
    have pu := price hu eu (by linarith) hh ((le_max_right _ _).trans (le_max_right _ _)) hPu18 same.2
    rw [same.1] at pu
    rcases C.fold_walk R.hi t hz (K := K) (by linarith) with
      hm | ⟨y, hy, e⟩ | ⟨hg, _⟩
    · exact finish ⟨_, _, hm, pt⟩ ⟨_, _, hm, pu⟩
    · apply pay y hy _ (by linarith [(face_strip pos hy.2).bounds])
      rw [gap, abs_le] at e
      unfold K at e
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at et ⊢
        simp only [own, A, ite_eq_right (show ¬ 0 < t by linarith)] at e
        linarith
      simp only [face, ite_true] at et ⊢
      simp only [own, A, ite_eq_left (show 0 < t by linarith)] at e
      linarith
    have near := fold_ref_near20 hd b (t := t) (by linarith)
    have hpath := (C.own t).drop R.idx R.hi.le
    have hPt25 : Pt ≤ 25 := by
      unfold Pt; exact max_le (by linarith [hb.2.2.1, C.r_lt])
        (max_le (by linarith [hb.2.2.1, C.r_pos]) (by linarith))
    have hPu25 : Pu ≤ 25 := by
      unfold Pu; exact max_le (by linarith [hb.2.2.1, C.r_lt])
        (max_le (by linarith [hb.2.2.1, C.r_pos]) (by linarith))
    have c1 : C.FoldCost R.idx t (C.own t R.idx) Pt := C.fold_cost_plain hpath (by linarith [pt, hk.1])
    have c2 : C.FoldCost R.idx u (C.own t R.idx) Pu := by
      rw [← same.1]; exact C.fold_cost_plain ((C.own u).drop R.idx R.hi.le) (by rw [same.1]; linarith [pu, hk.1])
    exact ⟨_, hpath.start, by linarith, by linarith, c1, c2⟩

private theorem cover_central (R : C.RowMark) (pos b : Bool) {s t u S l h : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2) (twice : tau R.row ≤ 16 + 2 * C.f)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 7 ≤ S ∧ S ≤ 38) {D0 : ℝ} (hD0 : C.trialBudget - 4 ≤ D0) (p : |R.input s| < tau R.row - D0)
    (es : face pos s = S) (et : face pos t = S - 45 - l) (eu : face pos u = S - 45 - h)
    (hl : 0 ≤ l) (hh : h ≤ 1) (elh : l ≤ h)
    (hC : away R pos b S centralRisk) :
    let a := displacement R s b
    R.FoldBoundary2 t u
      (max (a + 2 * C.r - l) (max (18 + l) (max (a + 2 * C.f - l) (tau R.row + 2 - l))))
      (max (a + 2 * C.r - h) (max (18 + h) (max (a + 2 * C.f - h) (tau R.row + 2 - h)))) := by
  intro a
  have hb := displacement_band R hD0 p tuned twice b
  have f := C.f_lt
  have g := C.f_add_r
  have hz := R.fold_out_mem hd b
  have es' : |s| = S := by rw [← face_abs pos, es, abs_of_pos (by linarith : 0 < S)]
  let Pt := max (a + 2 * C.r - l) (max (18 + l) (max (a + 2 * C.f - l) (tau R.row + 2 - l)))
  let Pu := max (a + 2 * C.r - h) (max (18 + h) (max (a + 2 * C.f - h) (tau R.row + 2 - h)))
  let M := max (a + C.f) (tau R.row + C.r)
  have hPt25 : Pt ≤ 25 := by
    unfold Pt
    exact max_le (by linarith [hb.2.2.1, C.r_lt])
      (max_le (by linarith) (max_le (by linarith [hb.2.2.2.1]) (by linarith)))
  have hPu25 : Pu ≤ 25 := by
    unfold Pu
    exact max_le (by linarith [hb.2.2.1, C.r_lt])
      (max_le (by linarith) (max_le (by linarith [hb.2.2.2.1]) (by linarith)))
  have finish (c : C.FoldCost (R.idx + 1) t (foldOut R.row b) Pt)
      (c' : C.FoldCost (R.idx + 1) u (foldOut R.row b) Pu) : R.FoldBoundary2 t u Pt Pu :=
    ⟨_, (fold_edge_mem b).1, by linarith [(fold_edge_mem b).2], by linarith [(fold_edge_mem b).2],
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c,
      C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c'⟩
  have pay (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row b) y)
      (low : -90 + C.f + a ≤ S + face pos y) (high : S + face pos y ≤ 90 + M) :
      R.FoldBoundary2 t u Pt Pu := by
    have m := C.splice (C.bridge_step R.hi (R.controlled hs).path b) hy
    change C.Phi (s + y) < a at m
    rw [C.phi_eq_min, ← face_abs pos, face_add, es, min_lt_iff] at m
    have end_c {v d Pv : ℝ} (ev : face pos v = S - 45 - d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
        (h1 : a + 2 * C.r - d ≤ Pv) (h2 : 18 + d ≤ Pv) (h3a : a + 2 * C.f - d ≤ Pv)
        (h3b : tau R.row + 2 - d ≤ Pv) :
        C.FoldCost (R.idx + 1) v (foldOut R.row b) Pv := by
      apply C.fold_cost_plain hy
      rw [C.phi_eq_min, ← face_abs pos, face_add, ev,
        show S - 45 - d + face pos y = S + face pos y - 45 - d by ring]
      have hM : M + C.f - d ≤ Pv := by
        unfold M
        rcases le_total (a + C.f) (tau R.row + C.r) with e | e
        · rw [max_eq_right e]; linarith
        · rw [max_eq_left e]; linarith
      exact interval_price_asym C (M := M) hd0 hd1 (by linarith [hb.2.2.1])
        (by linarith [hb.2.2.1, C.r_pos]) high m h1 (.inr ⟨h2, hC y hy⟩) hM (.inl low)
    exact finish
      (end_c et hl (by linarith) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
      (end_c eu (by linarith) hh (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  rcases le_total (a + C.f) S with z | z
  · have hm1 : a + C.f ≤ M := le_max_left _ _
    have hm2 : tau R.row + C.r ≤ M := le_max_right _ _
    have as_b := C.A_bounds s
    have hp := (R.controlled hs).path
    have finish' (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row b) y)
        (hc : C.gap C.n s y ≤ Nval - (|s| + C.A s - M)) : R.FoldBoundary2 t u Pt Pu := by
      apply pay y hy (by linarith [(face_strip pos hy.2).bounds])
      rw [gap, abs_le, es'] at hc
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at es ⊢
        simp only [own, A, ite_eq_left (show 0 < s by linarith)] at hc
        linarith
      simp only [face, ite_true] at es ⊢
      simp only [own, A, ite_eq_right (show ¬ 0 < s by linarith)] at hc
      linarith
    rcases C.fold_walk R.hi s hz (K := |s| + C.A s - M) (by linarith [hb.1, C.budget_ge, C.f_pos]) with
      hm | ⟨y, hy, hu'⟩ | ⟨hg, hw, y, hy, hu'⟩
    · have e := C.fold_bridge (C.bridge_step R.hi hp b) hm
      change C.Phi (s + C.own s C.n) < a + (|s| + C.A s - M) at e
      rw [C.phi_eq_min, C.own_end hs.1, min_lt_iff] at e
      rcases e with e | e <;> exfalso <;> linarith
    · exact finish' y hy hu'
    have hown : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
    have hgap : C.gap R.idx s (R.input s) ≤ Hval + 20 :=
      (abs_sub _ _).trans (by linarith [C.budget_ge])
    have band : -20 ≤ tau R.row ∧ tau R.row ≤ 44 := by
      have e := abs_le.mp hd
      constructor <;> linarith
    have ea20 : |R.input s + R.row.step b - foldOut R.row b| ≤ 20 := by
      change a ≤ 20; linarith [hb.2.2.1, C.r_pos]
    exact finish' y hy (C.fold_translated_sharp (M := M) (by linarith [hb.1, C.budget_ge]) R.hi hs.1 hp b hz band
      (by unfold tau at hm2; linarith) ea20 hb.2.2.2.2.1
      (show C.gap R.idx s (R.input s) + a ≤ Nval - (|s| + C.A s - M) by linarith [hb.2.2.1, C.r_pos])
      hg hw hu')
  · let K := a + C.f + C.A t - S
    have at' := C.A_bounds t
    have hk : 0 ≤ K ∧ K ≤ 20 := by unfold K; constructor <;> linarith [hb.2.2.2.1]
    have same : C.own u = C.own t ∧ C.A u = C.A t := by
      unfold own A
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at et eu
        simp only [ite_eq_right (show ¬ 0 < t by linarith), ite_eq_right (show ¬ 0 < u by linarith), and_self]
      simp only [face, ite_true] at et eu
      simp only [ite_eq_left (show 0 < t by linarith), ite_eq_left (show 0 < u by linarith), and_self]
    have price {v d Pv : ℝ} (hv : Mesh v) (ev : face pos v = S - 45 - d)
        (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h3 : a + 2 * C.f - d ≤ Pv) (h18 : 18 ≤ Pv) (eqA : C.A v = C.A t) :
        Qval - Pv + K ≤ C.Phi (v + C.own v C.n) := by
      rw [C.phi_eq_min, C.own_end hv.1, ← face_abs pos, ev, abs_of_neg (by linarith : S - 45 - d < 0),
        eqA, le_min_iff]
      unfold K
      constructor <;> linarith [hb.2.2.1, C.r_pos]
    have hPt18 : 18 ≤ Pt := by
      have : 18 + l ≤ Pt := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hPu18 : 18 ≤ Pu := by
      have : 18 + h ≤ Pu := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have pt := price ht et hl (by linarith)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hPt18 rfl
    have pu := price hu eu (by linarith) hh
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hPu18 same.2
    rw [same.1] at pu
    rcases C.fold_walk R.hi t hz (K := K) (by linarith) with
      hm | ⟨y, hy, e⟩ | ⟨hg, _⟩
    · exact finish ⟨_, _, hm, pt⟩ ⟨_, _, hm, pu⟩
    · apply pay y hy _ (by linarith [(face_strip pos hy.2).bounds, le_max_left (a + C.f) (tau R.row + C.r)])
      rw [gap, abs_le] at e
      unfold K at e
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at et ⊢
        simp only [own, A, ite_eq_right (show ¬ 0 < t by linarith)] at e
        linarith
      simp only [face, ite_true] at et ⊢
      simp only [own, A, ite_eq_left (show 0 < t by linarith)] at e
      linarith
    have near := fold_ref_near20 hd b (t := t) (by linarith)
    have hpath := (C.own t).drop R.idx R.hi.le
    have c1 : C.FoldCost R.idx t (C.own t R.idx) Pt := C.fold_cost_plain hpath (by linarith [pt, hk.1])
    have c2 : C.FoldCost R.idx u (C.own t R.idx) Pu := by
      rw [← same.1]; exact C.fold_cost_plain ((C.own u).drop R.idx R.hi.le) (by rw [same.1]; linarith [pu, hk.1])
    exact ⟨_, hpath.start, by linarith, by linarith, c1, c2⟩

private theorem double_true (R : C.RowMark) {a t u : ℝ} (hd : k R.row ≤ 20)
    (tuned : tau R.row ≤ 17 + C.f / 2)
    (ha : Mesh a) (ht : Mesh t) (hu : Mesh u)
    (dt : 46 ≤ |a - t| ∧ |a - t| ≤ 47) (du : 47 ≤ |a - u| ∧ |a - u| ≤ 48)
    (input : Hval - 25 ≤ |R.input a| ∨
      (tau R.row < |R.input a| ∧ |R.input a| ≤ 30)) (hi : 16 < tau R.row) :
    R.FoldBoundary2 t u 19 18 := by
  have trial : ∃ (y : ℝ) (b : Bool),
      InStrip y ∧ Hval - 25 ≤ |y| ∧ y + R.row.step b = R.x a := by
    rcases input with h | ⟨e, f⟩
    · exact ⟨_, _, R.mem ha, h, rfl⟩
    have cut := abs_le.mp ((p0_abs R.row).trans (max_le le_rfl (by linarith)))
    rcases lt_abs.mp e with l | l
    · refine ⟨R.input a - R.row.size, true, ?_, ?_, ?_⟩
      · change |R.input a - R.row.size| ≤ Hval
        unfold tau at l hi tuned
        rw [abs_le]; constructor <;> linarith [le_abs_self (R.input a), C.f_lt]
      · unfold tau at hi
        linarith [neg_le_abs (R.input a - R.row.size), le_abs_self (R.input a)]
      rw [RowMark.x, projVal, projBit, decide_eq_false (by linarith : ¬ R.input a < p0 R.row),
          Row.step_up, Row.step_down, Row.size]
      ring
    refine ⟨R.input a + R.row.size, false, ?_, ?_, ?_⟩
    · change |R.input a + R.row.size| ≤ Hval
      unfold tau at l hi tuned
      rw [abs_le]; constructor <;> linarith [neg_le_abs (R.input a), C.f_lt]
    · unfold tau at hi
      linarith [le_abs_self (R.input a + R.row.size), neg_le_abs (R.input a)]
    rw [RowMark.x, projVal, projBit, decide_eq_true (by linarith : R.input a < p0 R.row),
        Row.step_up, Row.step_down, Row.size]
    ring
  obtain ⟨y, b, hy, near, eq⟩ := trial
  have pay (v P : ℝ) (hv : Mesh v) (d : 46 ≤ |a - v| ∧ |a - v| ≤ 48)
      (hP1 : tau R.row + 2 - (|a - v| - Qval) ≤ P) (hP2 : P ≤ 20) :
      C.FoldCost R.idx v y P := by
    apply C.fold_cost_prepend R.hi hy b
    change C.FoldCost (R.idx + 1) v (y + R.row.step b) _
    rw [eq]
    apply R.fold_true_price (by linarith) hd ha hv
    · refine ⟨tau R.row + C.r, by linarith [C.r_pos], by linarith, ?_⟩
      constructor <;> linarith [C.f_add_r, C.f_lt]
    rcases ha.1.cases with g | g
    · apply mul_nonneg (by linarith)
      rcases le_abs.mp d.1 with m | m <;> linarith [abs_le.mp hv.1.2]
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    rcases le_abs.mp d.1 with m | m <;> linarith [abs_le.mp hv.1.2]
  exact ⟨y, hy, by linarith, by linarith,
    pay t 19 ht ⟨dt.1, by linarith⟩ (by linarith [C.f_lt]) (by norm_num),
    pay u 18 hu ⟨by linarith, du.2⟩ (by linarith [C.f_lt]) (by norm_num)⟩

private theorem double_lift (R : C.RowMark) (pos : Bool) {s a S : ℝ}
    (hs : Mesh s) (ha : Mesh a)
    (es : face pos s = S) (ea : face pos a = 21)
    (mag : S = 19 ∨ S = 20) {D0 : ℝ} (hD0 : 16.5 ≤ D0) (p : |R.input s| < tau R.row - D0)
    (tuned : tau R.row ≤ 17 + C.f / 2) :
    Hval - 25 ≤ |R.input a| ∨ |R.input a| ≤ 30 := by
  have e : 16.5 < tau R.row := by linarith [abs_nonneg (R.input s)]
  have kpos : k R.row = tau R.row := abs_of_pos (by linarith)
  have hs_range : 19 ≤ S ∧ S ≤ 20 := by rcases mag with rfl | rfl <;> constructor <;> norm_num
  have win : |R.V a - R.V s| ≤ 28 := by
    cases pos
    · simp only [face, Bool.false_eq_true, ite_false] at es ea
      have a' : Window true a := ⟨Half.of_pos ha (by linarith), fun _ => by constructor <;> linarith⟩
      have s' : Window true s := ⟨Half.of_pos hs (by linarith), fun _ => by constructor <;> linarith⟩
      rw [R.V_pos a'.1, R.V_pos s'.1]
      have h := R.F_bound a' s' (.inl (by rw [abs_of_nonneg (by linarith)]; linarith))
      rw [abs_of_nonneg (by linarith : 0 ≤ a - s)] at h
      norm_num [liftErr, loss] at h
      linarith [C.f_lt]
    simp only [face, ite_true] at es ea
    have a' : Window true (a + Qval) := ⟨Half.of_neg ha (by linarith), fun _ => by constructor <;> linarith⟩
    have s' : Window true (s + Qval) := ⟨Half.of_neg hs (by linarith), fun _ => by constructor <;> linarith⟩
    have va := R.V_neg a'.1
    have vs := R.V_neg s'.1
    rw [add_sub_cancel_right] at va vs
    rw [va, vs, sub_sub_sub_cancel_right]
    have h := R.G_bound a' s' (.inl (by rw [abs_of_nonpos (by linarith)]; linarith))
    rw [abs_of_nonpos (by linarith : a + Qval - (s + Qval) ≤ 0)] at h
    norm_num [liftErr, loss] at h
    linarith [C.f_lt]
  by_cases large : Hval - 25 ≤ |R.input a|
  · exact .inl large
  have rad : R.radius = 0 := by unfold RowMark.radius W; rw [kpos]; unfold tau; ring
  have same (v : ℝ) : ModW (W R.row) (R.input v - R.row.u) (R.V v) := by
    obtain ⟨g, l, m, _⟩ := R.input_error v
    rw [rad, add_zero, abs_nonpos_iff, sub_eq_zero] at l
    rwa [l] at m
  have h := (same a).sub (same s)
  rw [sub_sub_sub_cancel_right] at h
  have f := h.unwrap win (by unfold W; rw [kpos]; linarith [abs_sub (R.input a) (R.input s), C.f_lt])
  right
  linarith [abs_sub_abs_le_abs_sub (R.input a) (R.input s), C.f_lt]

private theorem double_end (R : C.RowMark) (pos b : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u) (mag : S = 19 ∨ S = 20)
    {D0 : ℝ} (hD0 : 16.5 ≤ D0) (p : |R.input s| < tau R.row - D0)
    (es : face pos s = S) (et : face pos t = S - 45) (eu : face pos u = S - 46)
    (hi : ¬ away R pos b S upperRisk) (lo : ¬ away R pos (!b) S reverseRisk) :
    ∃ Pt Pu : ℝ, Pt ≤ C.trialBudget ∧ Pu ≤ C.trialBudget ∧
      Pt + Pu ≤ 84 - C.threshold - 1 ∧ R.FoldBoundary2 t u Pt Pu := by
  unfold away at hi lo
  push Not at hi lo
  obtain ⟨y, hy, high⟩ := hi
  obtain ⟨z, hz, low⟩ := lo
  let a := face pos 21
  have ha : Mesh a := face_mesh pos (by norm_num [Label, Qval])
  have ea : face pos a = 21 := face_twice _ _
  have da : |a| = 21 := by rw [← face_abs pos, ea]; norm_num
  have hS : 19 ≤ S ∧ S ≤ 20 := by rcases mag with rfl | rfl <;> constructor <;> norm_num
  have dt : |a - t| = 66 - S := by
    rw [← face_abs_sub pos, ea, et, abs_of_pos (by linarith : 0 < 21 - (S - 45))]
    ring
  have du : |a - u| = 67 - S := by
    rw [← face_abs_sub pos, ea, eu, abs_of_pos (by linarith : 0 < 21 - (S - 46))]
    ring
  have htau : 16.5 < tau R.row := by linarith [abs_nonneg (R.input s)]
  rcases le_or_gt |R.input a| (tau R.row) with short | bad
  case inr =>
    have choice := (double_lift R pos hs ha es ea mag hD0 p tuned).imp_right (fun e => And.intro bad e)
    exact ⟨19, 18, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith [C.threshold_le],
      double_true R hd tuned ha ht hu (by rw [dt]; constructor <;> linarith)
        (by rw [du]; constructor <;> linarith) choice (by linarith)⟩
  have cost_az : 21 - C.f ≤ C.Phi (a + z) := by
    unfold reverseRisk at low
    have hz_lo := (face_strip pos hz.2).bounds.1
    rw [C.phi_eq_min, ← face_abs pos, face_add, ea,
      abs_of_neg (by linarith [C.f_lt] : 21 + face pos z < 0), le_min_iff]
    constructor <;> linarith [C.f_lt, C.r_lt]
  have hp := (R.controlled ha).path
  have cl := cost_az.trans_lt (C.splice (C.bridge_step R.hi hp (!b)) hz)
  change 21 - C.f < |R.input a + R.row.step (!b) - foldOut R.row (!b)| at cl
  let D := 13 + 2 * C.f
  have pair : |R.input a + R.row.step b - foldOut R.row b| ≤ D ∧
      (if b then foldOut R.row b ≤ R.input a + R.row.step b else
        R.input a + R.row.step b ≤ foldOut R.row b) := by
    have e := C.f_lt
    unfold D
    unfold tau Row.size at tuned short
    rw [abs_le] at short
    cases b <;>
      simp only [foldOut, foldEdge, Row.step_up, Row.step_down, ite_true, ite_false,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, abs_le] at cl ⊢ <;>
      rcases lt_abs.mp cl with h | h <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  let M := max (tau R.row + C.r) (D + C.f)
  have hM1 : tau R.row + C.r ≤ M := le_max_left _ _
  have hM2 : D + C.f ≤ M := le_max_right _ _
  have own : |C.own a R.idx| ≤ Hval := (C.own a).mem _ R.hi.le
  have hgap : C.gap R.idx a (R.input a) ≤ Hval + 20 :=
    (abs_sub _ _).trans (by linarith [C.f_lt])
  have side_a {v Pv : ℝ} (hv : Mesh v) (hsp : SidePrice a v)
      (hPv25 : Pv ≤ 25)
      (h1 : D + 2 * C.r - (|a - v| - Qval) ≤ Pv)
      (h2 : D + 2 + (|a - v| - Qval) ≤ Pv)
      (h3 : M + C.f - (|a - v| - Qval) ≤ Pv) :
      C.FoldCost (R.idx + 1) v (foldOut R.row b) Pv := by
    exact C.side_large_ex (D := D) (M := M) (by unfold D; linarith [C.f_pos])
      (by unfold D; linarith [C.f_lt]) hPv25
      (by unfold M D; linarith [le_max_right (tau R.row + C.r) (13 + 2 * C.f + C.f), C.f_pos])
      R.hi ha.1 hv.1 hsp hp b (R.fold_out_mem hd b) hd pair.1 pair.2
      (.inl ⟨by unfold tau at hM1; linarith, by
        change C.gap R.idx a (R.input a) + |R.input a + R.row.step b - foldOut R.row b| ≤ _
        linarith [C.A_bounds a, C.f_lt, C.f_pos, C.r_pos, pair.1]⟩)
      (by unfold D; linarith [C.f_lt])
      ⟨hM2, by linarith [C.A_bounds a, C.f_add_r, C.f_lt, C.f_pos, hM2]⟩ h1 h2 h3
  have htb_cases : (C.f ≤ 5 / 3 ∧ C.threshold = 41 ∧ C.trialBudget = 41 / 2) ∨
      (5 / 3 < C.f ∧ C.threshold = 42 - C.r ∧ C.trialBudget = 21 - C.r / 2) := by
    by_cases hf : C.f ≤ 5 / 3
    · left; refine ⟨hf, ?_, ?_⟩
      · unfold threshold; exact ite_eq_left hf
      · unfold trialBudget threshold; rw [ite_eq_left hf]
    · right; refine ⟨lt_of_not_ge hf, ?_, ?_⟩
      · unfold threshold; exact ite_eq_right hf
      · unfold trialBudget threshold; rw [ite_eq_right hf]; ring
  rcases mag with rfl | rfl
  ·
    let Pt := max (17 + 2 * C.f) (tau R.row)
    let Pu := 18 + C.f
    have hPt_def1 : 17 + 2 * C.f ≤ Pt := le_max_left _ _
    have hPt_def2 : tau R.row ≤ Pt := le_max_right _ _
    have hPt25 : Pt ≤ 25 := max_le (by linarith [C.f_lt]) (by linarith [C.f_lt])
    have hM_bound : M + C.f - 2 ≤ Pt := by
      unfold M D
      rcases le_total (tau R.row + C.r) (13 + 2 * C.f + C.f) with e | e
      · rw [max_eq_right e]; linarith [C.f_lt]
      · rw [max_eq_left e]; linarith [C.f_add_r]
    have c_t : C.FoldCost (R.idx + 1) t (foldOut R.row b) Pt :=
      side_a ht (by unfold SidePrice; rw [dt]; norm_num [Qval]) hPt25
        (by rw [dt]; unfold D; linarith [C.f_add_r, C.f_lt])
        (by rw [dt]; unfold D; linarith)
        (by rw [dt]; linarith [hM_bound])
    have c_u : C.FoldCost (R.idx + 1) u (foldOut R.row b) Pu := by
      apply C.fold_cost_plain hy
      unfold upperRisk at high
      rw [C.phi_eq_min, ← face_abs pos, face_add, eu,
        abs_of_pos (by linarith [C.f_lt] : 0 < (19 : ℝ) - 46 + face pos y), le_min_iff]
      have hy_hi := (face_strip pos hy.2).bounds.2
      unfold Pu
      constructor <;> linarith [C.f_add_r, C.f_lt, C.r_lt]
    refine ⟨Pt, Pu, ?_, ?_, ?_,
      ⟨_, (fold_edge_mem b).1, by linarith [(fold_edge_mem b).2],
        by linarith [(fold_edge_mem b).2, C.f_lt],
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c_t,
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c_u⟩⟩
    · rcases htb_cases with ⟨hf, _, htb⟩ | ⟨hf, _, htb⟩ <;> rw [htb] <;>
        exact max_le (by linarith [C.f_add_r, C.f_lt]) (by linarith [C.f_add_r, C.f_lt])
    · rcases htb_cases with ⟨hf, _, htb⟩ | ⟨hf, _, htb⟩ <;> rw [htb] <;>
        linarith [C.f_add_r, C.f_lt]
    · rcases htb_cases with ⟨hf, hth, _⟩ | ⟨hf, hth, _⟩ <;> rw [hth] <;>
        rcases max_choice (17 + 2 * C.f) (tau R.row) with hm | hm <;>
        unfold Pt Pu at * <;> rw [hm] <;> linarith [C.f_add_r, C.f_lt]
  ·
    let Pt := max (16 + 2 * C.f) (tau R.row + 1)
    let Pu := max (17 + 2 * C.f) (tau R.row)
    have hPt25 : Pt ≤ 25 := max_le (by linarith [C.f_lt]) (by linarith [C.f_lt])
    have hPu25 : Pu ≤ 25 := max_le (by linarith [C.f_lt]) (by linarith [C.f_lt])
    have hM_t : M + C.f - 1 ≤ Pt := by
      unfold M D Pt
      rcases le_total (tau R.row + C.r) (13 + 2 * C.f + C.f) with e | e
      · rw [max_eq_right e]; exact le_max_of_le_left (by linarith [C.f_lt])
      · rw [max_eq_left e]; exact le_max_of_le_right (by linarith [C.f_add_r])
    have hM_u : M + C.f - 2 ≤ Pu := by
      unfold M D Pu
      rcases le_total (tau R.row + C.r) (13 + 2 * C.f + C.f) with e | e
      · rw [max_eq_right e]; exact le_max_of_le_left (by linarith [C.f_lt])
      · rw [max_eq_left e]; exact le_max_of_le_right (by linarith [C.f_add_r])
    have c_t : C.FoldCost (R.idx + 1) t (foldOut R.row b) Pt :=
      side_a ht (by unfold SidePrice; rw [dt]; norm_num [Qval]) hPt25
        (by rw [dt]; unfold D Pt; exact le_max_of_le_left (by linarith [C.f_add_r, C.f_pos]))
        (by rw [dt]; unfold D Pt; exact le_max_of_le_left (by linarith))
        (by rw [dt]; linarith [hM_t])
    have c_u : C.FoldCost (R.idx + 1) u (foldOut R.row b) Pu :=
      side_a hu (by unfold SidePrice; rw [du]; norm_num [Qval]) hPu25
        (by rw [du]; unfold D Pu; exact le_max_of_le_left (by linarith [C.f_add_r, C.f_pos]))
        (by rw [du]; unfold D Pu; exact le_max_of_le_left (by linarith))
        (by rw [du]; linarith [hM_u])
    refine ⟨Pt, Pu, ?_, ?_, ?_,
      ⟨_, (fold_edge_mem b).1, by linarith [(fold_edge_mem b).2],
        by linarith [(fold_edge_mem b).2],
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c_t,
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c_u⟩⟩
    · rcases htb_cases with ⟨hf, _, htb⟩ | ⟨hf, _, htb⟩ <;> rw [htb] <;>
        exact max_le (by linarith [C.f_add_r, C.f_lt]) (by linarith [C.f_add_r, C.f_lt])
    · rcases htb_cases with ⟨hf, _, htb⟩ | ⟨hf, _, htb⟩ <;> rw [htb] <;>
        exact max_le (by linarith [C.f_add_r, C.f_lt]) (by linarith [C.f_add_r, C.f_lt])
    · rcases htb_cases with ⟨hf, hth, _⟩ | ⟨hf, hth, _⟩ <;> rw [hth] <;>
        rcases max_choice (16 + 2 * C.f) (tau R.row + 1) with hm1 | hm1 <;>
        rcases max_choice (17 + 2 * C.f) (tau R.row) with hm2 | hm2 <;>
        unfold Pt Pu at * <;> rw [hm1, hm2] <;> linarith [C.f_add_r, C.f_lt]

private theorem divide_direct {R : C.RowMark} {t u P Q : ℝ} (ht : Mesh t)
    (hp : P ≤ C.trialBudget) (hq : Q ≤ C.trialBudget) (hpq : P + Q ≤ 84 - C.threshold - |u - t|)
    (z : R.FoldBoundary2 t u P Q) : Divided R t u := by
  obtain ⟨y, hy, nearP, nearQ, c, d⟩ := z
  refine ⟨t, P, P, Q, P, ht, by rcases le_total t u with l | l
                                · exact .inl ⟨le_rfl, l⟩
                                exact .inr ⟨l, le_rfl⟩,
    hp, hp, by rw [sub_self, abs_zero, sub_zero]; linarith [C.budget_le, C.threshold_le, C.r_pos],
    hq, hp, by rw [add_comm]; exact hpq,
    ⟨y, hy, nearP, nearP, c, c⟩, ⟨y, hy, nearQ, nearP, d, c⟩⟩

private theorem split_budget {f r th tb D0 tau ab anb : ℝ}
    (hf0 : 0 < f) (hf2 : f < 2) (hfr : f + r = 2)
    (hcases : (f ≤ 5 / 3 ∧ th = 41 ∧ tb = 41 / 2) ∨ (5 / 3 < f ∧ th = 42 - r ∧ tb = 21 - r / 2))
    (hD0 : D0 = tb - 4) (htuned : tau ≤ 17 + f / 2) (htwice : tau ≤ 16 + 2 * f)
    (_hab : D0 < ab) (hanb : D0 < anb) (hsum : ab + anb = 2 * tau) :
    let Pb (d : ℝ) := max (ab + 2 * r - d) (max (ab + 2 + d) (18 + f - d))
    let Pnb (d : ℝ) := max (anb + 2 * r - d) (max (18 + d) (max (anb + 2 * f - d) (tau + 2 - d)))
    (Pnb 0 ≤ tb ∧ Pnb 1 ≤ tb ∧ Pnb 0 + Pnb 1 ≤ 84 - th - 1) ∨
    (Pb 0 ≤ tb ∧ Pb 1 ≤ tb ∧ Pb 0 + Pb 1 ≤ 84 - th - 1) ∨
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧
      Pb 0 ≤ tb ∧ Pb m ≤ tb ∧ Pb 0 + Pb m ≤ 84 - th - m ∧
      Pnb m ≤ tb ∧ Pnb 1 ≤ tb ∧ Pnb m + Pnb 1 ≤ 84 - th - (1 - m) := by
  intro Pb Pnb
  by_cases h1 : Pnb 0 ≤ tb ∧ Pnb 1 ≤ tb ∧ Pnb 0 + Pnb 1 ≤ 84 - th - 1
  · exact .inl h1
  by_cases h2 : Pb 0 ≤ tb ∧ Pb 1 ≤ tb ∧ Pb 0 + Pb 1 ≤ 84 - th - 1
  · exact .inr (.inl h2)
  right; right
  let m := min 1 (min (tb - ab - 2) ((84 - th - (ab + 2) - Pb 0) / 2))
  have hpb0_eq : Pb 0 = max (ab + 2 * r) (max (ab + 2) (18 + f)) := by unfold Pb; simp
  have hpb1_eq : Pb 1 = max (ab + 2 * r - 1) (max (ab + 3) (17 + f)) := by
    unfold Pb; exact congrArg₂ max rfl (congrArg₂ max (by ring) (by ring))
  have hpnb0_eq : Pnb 0 = max (anb + 2 * r) (max 18 (max (anb + 2 * f) (tau + 2))) := by
    unfold Pnb; simp
  have hpnb1_eq : Pnb 1 = max (anb + 2 * r - 1) (max 19 (max (anb + 2 * f - 1) (tau + 1))) := by
    unfold Pnb; exact congrArg₂ max rfl (congrArg₂ max (by norm_num) (congrArg₂ max rfl (by ring)))
  have hpb0_cases : Pb 0 = ab + 2 * r ∨ Pb 0 = ab + 2 ∨ Pb 0 = 18 + f := by
    rw [hpb0_eq]
    rcases max_choice (ab + 2 * r) (max (ab + 2) (18 + f)) with h | h
    · exact .inl h
    · rw [h]; rcases max_choice (ab + 2) (18 + f) with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  have hpb0_le : Pb 0 ≤ tb := by
    rw [hpb0_eq]
    rcases hcases with ⟨hf, hth, htb⟩ | ⟨hf, hth, htb⟩
    · refine max_le ?_ (max_le ?_ (by linarith))
      · by_contra! hbig
        have hp0 : Pnb 0 ≤ tb := by
          rw [hpnb0_eq]; exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
        have hp1 : Pnb 1 ≤ tb := by
          rw [hpnb1_eq]; exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
        exact h1 ⟨hp0, hp1, by linarith⟩
      · by_contra! hbig
        have hp0 : Pnb 0 ≤ tb := by
          rw [hpnb0_eq]; exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
        have hp1 : Pnb 1 ≤ tb := by
          rw [hpnb1_eq]; exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
        exact h1 ⟨hp0, hp1, by linarith⟩
    · exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hab_le : ab + 2 ≤ tb := ((le_max_left _ _).trans (le_max_right _ _)).trans (hpb0_eq ▸ hpb0_le)
  have h2tb : 2 * Pb 0 ≤ 84 - th := by
    rcases hcases with ⟨hf, hth, htb⟩ | ⟨hf, hth, htb⟩ <;> linarith
  have hm0 : 0 ≤ m := by
    unfold m
    have h_ab2 : ab + 2 ≤ Pb 0 := by rw [hpb0_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    exact le_min (by norm_num) (le_min (by linarith) (by linarith))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm_tb : m ≤ tb - ab - 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_sum : m ≤ (84 - th - (ab + 2) - Pb 0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hPb_m_tb : Pb m ≤ tb := by
    unfold Pb
    exact max_le (by linarith [le_max_left (ab + 2 * r) (max (ab + 2) (18 + f)), hpb0_eq])
      (max_le (by linarith) (by linarith [(le_max_right (ab + 2) (18 + f)).trans (le_max_right (ab + 2 * r) _), hpb0_eq]))
  have hPb_sum : Pb 0 + Pb m ≤ 84 - th - m := by
    unfold Pb
    rw [add_max, add_max]
    exact max_le (by linarith [le_max_left (ab + 2 * r) (max (ab + 2) (18 + f)), hpb0_eq])
      (max_le (by linarith) (by linarith [(le_max_right (ab + 2) (18 + f)).trans (le_max_right (ab + 2 * r) _), hpb0_eq]))
  have hm_eq : m = tb - ab - 2 ∨ m = (84 - th - (ab + 2) - Pb 0) / 2 := by
    rcases le_total 1 (min (tb - ab - 2) ((84 - th - (ab + 2) - Pb 0) / 2)) with h1m | h1m
    · exfalso
      have hm_one : m = 1 := min_eq_left h1m
      rw [hm_one] at hPb_m_tb hPb_sum
      exact h2 ⟨hpb0_le, hPb_m_tb, hPb_sum⟩
    · unfold m
      rw [min_eq_right h1m]
      rcases le_total (tb - ab - 2) ((84 - th - (ab + 2) - Pb 0) / 2) with e | e
      · left; exact min_eq_left e
      · right; exact min_eq_right e
  have hPnb_m_tb : Pnb m ≤ tb := by
    unfold Pnb
    rcases hcases with ⟨hf, hth, htb⟩ | ⟨hf, hth, htb⟩
    · rcases hm_eq with hm | hm
      · exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      · rcases hpb0_cases with hpb | hpb | hpb <;> rw [hpb] at hm <;>
          exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    · rcases hm_eq with hm | hm
      · exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      · rcases hpb0_cases with hpb | hpb | hpb <;> rw [hpb] at hm <;>
          exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hPnb_1_tb : Pnb 1 ≤ tb := by
    have h19 : 19 ≤ tb := by rcases hcases with ⟨_, _, htb⟩ | ⟨_, _, htb⟩ <;> linarith
    have hm_1 : anb + 2 * r - m ≤ Pnb m := le_max_left _ _
    have hm_3 : anb + 2 * f - m ≤ Pnb m := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hm_4 : tau + 2 - m ≤ Pnb m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [hpnb1_eq]
    exact max_le (by linarith) (max_le h19 (max_le (by linarith) (by linarith)))
  have hPnb_sum : Pnb m + Pnb 1 ≤ 84 - th - (1 - m) := by
    rcases hcases with ⟨hf, hth, htb⟩ | ⟨hf, hth, htb⟩
    · linarith
    · rw [hpnb1_eq]
      have hp1_ub : max (anb + 2 * r - 1) (max 19 (max (anb + 2 * f - 1) (tau + 1))) ≤
          max 19 (anb + 2 * f - 1) :=
        max_le (le_max_of_le_right (by linarith))
          (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_left (by linarith))))
      have hpm_ub : Pnb m ≤ max (18 + m) (anb + 2 * f - m) := by
        unfold Pnb
        exact max_le (le_max_of_le_right (by linarith))
          (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right (by linarith))))
      rcases max_choice (18 + m) (anb + 2 * f - m) with e1 | e1 <;>
        rcases max_choice 19 (anb + 2 * f - 1) with e2 | e2 <;>
        rw [e1] at hpm_ub <;> rw [e2] at hp1_ub
      · linarith
      · rcases hm_eq with hm | hm
        · linarith
        · rcases hpb0_cases with hpb | hpb | hpb <;> rw [hpb] at hm <;> linarith
      · rcases hm_eq with hm | hm
        · linarith
        · rcases hpb0_cases with hpb | hpb | hpb <;> rw [hpb] at hm <;> linarith
      · rcases hm_eq with hm | hm
        · linarith
        · rcases hpb0_cases with hpb | hpb | hpb <;> rw [hpb] at hm <;> linarith
  exact ⟨m, hm0, hm1, hpb0_le, hPb_m_tb, hPb_sum, hPnb_m_tb, hPnb_1_tb, hPnb_sum⟩

private theorem divide_labels_central_small (R : C.RowMark) (pos b : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2) (twice : tau R.row ≤ 16 + 2 * C.f)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 7 ≤ S ∧ S ≤ 38) (p : |R.input s| < tau R.row - (C.trialBudget - 4))
    (es : face pos s = S) (et : face pos t = S - 45) (eu : face pos u = S - 46)
    (hi : 16 < tau R.row ∧ tau R.row ≤ 18) (htu : |u - t| = 1)
    (hb : awayEnds R pos b S) (bc : away R pos b S centralRisk)
    (hsmall : displacement R s b + 2 * C.r ≤ C.trialBudget) :
    Divided R t u := by
  have hb_band := displacement_band R le_rfl p tuned twice b
  have htb_cases : (C.f ≤ 5 / 3 ∧ C.threshold = 41 ∧ C.trialBudget = 41 / 2) ∨
      (5 / 3 < C.f ∧ C.threshold = 42 - C.r ∧ C.trialBudget = 21 - C.r / 2) := by
    by_cases hf : C.f ≤ 5 / 3
    · left; exact ⟨hf, by unfold threshold; exact ite_eq_left hf,
        by unfold trialBudget threshold; rw [ite_eq_left hf]⟩
    · right; exact ⟨lt_of_not_ge hf, by unfold threshold; exact ite_eq_right hf,
        by unfold trialBudget threshold; rw [ite_eq_right hf]; ring⟩
  have hM18 : ∀ y, C.Suffix (R.idx + 1) (foldOut R.row b) y → S + face pos y ≤ 108 →
      -72 ≤ S + face pos y →
      C.FoldCost (R.idx + 1) t (foldOut R.row b) (max (displacement R s b + 2 * C.r) (18 + C.f)) ∧
      C.FoldCost (R.idx + 1) u (foldOut R.row b) (max (displacement R s b + 2 * C.r - 1) 19) := by
    intro y hy hhi hlo
    have m := C.splice (C.bridge_step R.hi (R.controlled hs).path b) hy
    change C.Phi (s + y) < displacement R s b at m
    rw [C.phi_eq_min, ← face_abs pos, face_add, es, min_lt_iff] at m
    constructor
    · apply C.fold_cost_plain hy
      rw [C.phi_eq_min, ← face_abs pos, face_add, et,
        show S - 45 + face pos y = S + face pos y - 45 - 0 by ring]
      exact interval_price_asym C (M := 18) le_rfl (by norm_num)
        (by linarith [hb_band.2.2.1]) (by linarith [hb_band.2.2.1, C.r_pos]) (by linarith) m
        (by linarith [le_max_left (displacement R s b + 2 * C.r) (18 + C.f)])
        (.inr ⟨by linarith [le_max_right (displacement R s b + 2 * C.r) (18 + C.f), C.f_pos], bc y hy⟩)
        (by linarith [le_max_right (displacement R s b + 2 * C.r) (18 + C.f)])
        (.inr ⟨hlo, by linarith [hb_band.2.2.2.1], hb.1 y hy⟩)
    · apply C.fold_cost_plain hy
      rw [C.phi_eq_min, ← face_abs pos, face_add, eu,
        show S - 46 + face pos y = S + face pos y - 45 - 1 by ring]
      exact interval_price_asym C (M := 18) (by norm_num) le_rfl
        (by linarith [hb_band.2.2.1]) (by linarith [hb_band.2.2.1, C.r_pos]) (by linarith) m
        (le_max_left _ _) (.inr ⟨by linarith [le_max_right (displacement R s b + 2 * C.r - 1) 19], bc y hy⟩)
        (by linarith [le_max_right (displacement R s b + 2 * C.r - 1) 19, C.f_lt])
        (.inr ⟨hlo, by linarith [hb_band.2.2.2.1], hb.1 y hy⟩)
  let Pt := max (displacement R s b + 2 * C.r) (18 + C.f)
  let Pu := max (displacement R s b + 2 * C.r - 1) 19
  have hPt_tb : Pt ≤ C.trialBudget := by
    unfold Pt
    rcases htb_cases with ⟨hf, _, htb⟩ | ⟨hf, _, htb⟩ <;> rw [htb] <;>
      exact max_le (by linarith) (by linarith [C.f_add_r])
  have hPu_tb : Pu ≤ C.trialBudget := by
    unfold Pu; exact max_le (by linarith) (by linarith [C.budget_ge])
  have hsum_tu : Pt + Pu ≤ 84 - C.threshold - |u - t| := by
    rw [htu]
    rcases htb_cases with ⟨hf, hth, htb⟩ | ⟨hf, hth, htb⟩
    · linarith
    · have hPu_ub : Pu ≤ 19 + C.f / 2 := max_le (by linarith [C.f_add_r]) (by linarith [C.f_pos])
      linarith [C.f_add_r, C.f_lt]
  have hfb : R.FoldBoundary2 t u Pt Pu := by
    have hz := R.fold_out_mem hd b
    have es' : |s| = S := by rw [← face_abs pos, es, abs_of_pos (by linarith : 0 < S)]
    have fin (c1 : C.FoldCost (R.idx + 1) t (foldOut R.row b) Pt)
        (c2 : C.FoldCost (R.idx + 1) u (foldOut R.row b) Pu) : R.FoldBoundary2 t u Pt Pu :=
      ⟨_, (fold_edge_mem b).1, by linarith [(fold_edge_mem b).2, C.budget_le],
        by linarith [(fold_edge_mem b).2, C.budget_le],
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c1,
        C.fold_cost_prepend R.hi (fold_edge_mem b).1 (!b) c2⟩
    rcases le_total 18 S with z | z
    · let M := max 18 (max (displacement R s b + C.f) (tau R.row + C.r))
      have hm2 : displacement R s b + C.f ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : tau R.row + C.r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hm_ub : M < 21 := max_lt (by norm_num) (max_lt (by linarith [hb_band.2.2.2.1]) (by linarith [C.f_pos, C.f_add_r]))
      have finish' (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row b) y)
          (hc : C.gap C.n s y ≤ Nval - (|s| + C.A s - M)) : R.FoldBoundary2 t u Pt Pu := by
        have hhi : S + face pos y ≤ 108 := by
          have hi90 : S + face pos y ≤ 90 + M := by
            rw [gap, abs_le, es'] at hc
            cases pos
            · simp only [face, Bool.false_eq_true, ite_false] at es ⊢
              simp only [own, A, ite_eq_left (show 0 < s by linarith)] at hc; linarith
            simp only [face, ite_true] at es ⊢
            simp only [own, A, ite_eq_right (show ¬ 0 < s by linarith)] at hc; linarith
          by_contra! hgt; exact hb.2 y hy ⟨hgt, by linarith⟩
        have hc2 := hM18 y hy hhi (by linarith [(face_strip pos hy.2).bounds])
        exact fin hc2.1 hc2.2
      have hp := (R.controlled hs).path
      rcases C.fold_walk R.hi s hz (K := |s| + C.A s - M) (by linarith [C.A_bounds s, C.f_lt, le_max_left 18 (max (displacement R s b + C.f) (tau R.row + C.r))]) with
        hm | ⟨y, hy, hu'⟩ | ⟨hg, hw, y, hy, hu'⟩
      · have e := C.fold_bridge (C.bridge_step R.hi hp b) hm
        change C.Phi (s + C.own s C.n) < displacement R s b + (|s| + C.A s - M) at e
        rw [C.phi_eq_min, C.own_end hs.1, min_lt_iff] at e
        rcases e with e | e <;> exfalso <;> linarith [C.A_bounds s, C.f_lt, C.f_add_r]
      · exact finish' y hy hu'
      have hown : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
      have hgap : C.gap R.idx s (R.input s) ≤ Hval + 20 :=
        (abs_sub _ _).trans (by linarith [C.budget_ge])
      have hsz : |(C.body[R.idx]'R.hi).size - Hval| ≤ 20 := hd
      have hm3' : (C.body[R.idx]'R.hi).size - Hval + C.r ≤ M := hm3
      exact finish' y hy (C.fold_translated_sharp (M := M) (by linarith [le_max_left 18 (max (displacement R s b + C.f) (tau R.row + C.r))])
        R.hi hs.1 hp b hz ⟨(abs_le.mp hsz).1, by linarith [(abs_le.mp hsz).2]⟩ (by linarith [hm3'])
        (by change displacement R s b ≤ 20; linarith [hb_band.2.2.1, C.r_pos]) hb_band.2.2.2.2.1
        (by change C.gap R.idx s (R.input s) + displacement R s b ≤ _; linarith [C.A_bounds s, C.f_lt, hb_band.2.2.1, C.r_pos, le_max_left 18 (max (displacement R s b + C.f) (tau R.row + C.r))])
        hg hw hu')
    · let K := 18 + C.A t - S
      have at' := C.A_bounds t
      have same : C.own u = C.own t ∧ C.A u = C.A t := by
        unfold own A
        cases pos
        · simp only [face, Bool.false_eq_true, ite_false] at et eu
          simp only [ite_eq_right (show ¬ 0 < t by linarith), ite_eq_right (show ¬ 0 < u by linarith), and_self]
        simp only [face, ite_true] at et eu
        simp only [ite_eq_left (show 0 < t by linarith), ite_eq_left (show 0 < u by linarith), and_self]
      have pt_ref : Qval - Pt + K ≤ C.Phi (t + C.own t C.n) := by
        rw [C.phi_eq_min, C.own_end ht.1, ← face_abs pos, et, abs_of_neg (by linarith : S - 45 < 0), le_min_iff]
        unfold K Pt; constructor <;> linarith [le_max_right (displacement R s b + 2 * C.r) (18 + C.f), C.f_add_r, C.f_lt]
      have pu_ref : Qval - Pu + K ≤ C.Phi (u + C.own u C.n) := by
        rw [C.phi_eq_min, C.own_end hu.1, ← face_abs pos, eu, abs_of_neg (by linarith : S - 46 < 0), same.2, le_min_iff]
        unfold K Pu; constructor <;> linarith [le_max_right (displacement R s b + 2 * C.r - 1) 19, C.f_add_r, C.f_lt]
      rw [same.1] at pu_ref
      rcases C.fold_walk R.hi t hz (K := K) (by unfold K; linarith [C.f_lt]) with
        hm | ⟨y, hy, e⟩ | ⟨hg, _⟩
      · exact fin ⟨_, _, hm, pt_ref⟩ ⟨_, _, hm, pu_ref⟩
      · have hlo : -72 ≤ S + face pos y := by
          rw [gap, abs_le] at e; unfold K at e
          cases pos
          · simp only [face, Bool.false_eq_true, ite_false] at et ⊢
            simp only [own, A, ite_eq_right (show ¬ 0 < t by linarith)] at e; linarith
          simp only [face, ite_true] at et ⊢
          simp only [own, A, ite_eq_left (show 0 < t by linarith)] at e; linarith
        have hc2 := hM18 y hy (by linarith [(face_strip pos hy.2).bounds]) hlo
        exact fin hc2.1 hc2.2
      have near := fold_ref_near20 hd b (t := t) (by unfold K at hg; linarith [C.f_lt])
      have hpath := (C.own t).drop R.idx R.hi.le
      exact ⟨_, hpath.start, by linarith [C.budget_le], by linarith [C.budget_le],
        C.fold_cost_plain hpath (by unfold K at pt_ref; linarith [pt_ref, at'.1]),
        by rw [← same.1]; exact C.fold_cost_plain ((C.own u).drop R.idx R.hi.le) (by rw [same.1]; unfold K at pu_ref; linarith [pu_ref, at'.1])⟩
  exact divide_direct ht hPt_tb hPu_tb hsum_tu hfb

private theorem divide_labels_central_large (R : C.RowMark) (pos b : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2) (twice : tau R.row ≤ 16 + 2 * C.f)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u)
    (mag : 7 ≤ S ∧ S ≤ 38) (p : |R.input s| < tau R.row - (C.trialBudget - 4))
    (es : face pos s = S) (et : face pos t = S - 45) (eu : face pos u = S - 46)
    (htu : |u - t| = 1)
    (hbig : C.trialBudget < displacement R s b + 2 * C.r) :
    Divided R t u := by
  have hb_band := displacement_band R le_rfl p tuned twice b
  have hnb_band := displacement_band R le_rfl p tuned twice (!b)
  have hf_lt1 : C.f < 1 ∧ C.threshold = 41 ∧ C.trialBudget = 41 / 2 := by
    by_cases hf : C.f ≤ 5 / 3
    · have hth : C.threshold = 41 := by unfold threshold; exact ite_eq_left hf
      have htb : C.trialBudget = 41 / 2 := by unfold trialBudget threshold; rw [ite_eq_left hf]
      exact ⟨by linarith [hb_band.2.2.1, C.f_add_r], hth, htb⟩
    · exfalso
      have htb : C.trialBudget = 21 - C.r / 2 := by unfold trialBudget threshold; rw [ite_eq_right hf]; ring
      linarith [hb_band.2.2.1, C.f_add_r]
  have hanb_ub : displacement R s (!b) < 17.5 - C.f ∧ 1 / 2 < C.f := by
    have h1 : 16.5 + 2 * C.f < displacement R s b := by linarith [C.f_add_r]
    have h2 : displacement R s (!b) = 2 * tau R.row - displacement R s b := by linarith [hb_band.2.2.2.2.2]
    exact ⟨by linarith, by linarith [hnb_band.1]⟩
  have hfb : R.FoldBoundary2 t u 20 20 := by
    let a := displacement R s (!b)
    let M := max (a + C.f) (tau R.row + C.r)
    have hz := R.fold_out_mem hd (!b)
    have es' : |s| = S := by rw [← face_abs pos, es, abs_of_pos (by linarith : 0 < S)]
    have fin (c1 : C.FoldCost (R.idx + 1) t (foldOut R.row (!b)) 20)
        (c2 : C.FoldCost (R.idx + 1) u (foldOut R.row (!b)) 20) : R.FoldBoundary2 t u 20 20 :=
      ⟨_, (fold_edge_mem (!b)).1, by linarith [(fold_edge_mem (!b)).2], by linarith [(fold_edge_mem (!b)).2],
        C.fold_cost_prepend R.hi (fold_edge_mem (!b)).1 (!(!b)) c1,
        C.fold_cost_prepend R.hi (fold_edge_mem (!b)).1 (!(!b)) c2⟩
    have pay (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row (!b)) y)
        (low : -90 + C.f + a ≤ S + face pos y) (high : S + face pos y ≤ 90 + M) :
        R.FoldBoundary2 t u 20 20 := by
      have m := C.splice (C.bridge_step R.hi (R.controlled hs).path (!b)) hy
      change C.Phi (s + y) < a at m
      rw [C.phi_eq_min, ← face_abs pos, face_add, es, min_lt_iff] at m
      have hM20 : M + C.f ≤ 20 := add_le_of_le_sub_right (max_le (by linarith) (by linarith [C.f_add_r]))
      refine fin ?_ ?_
      · apply C.fold_cost_plain hy
        rw [C.phi_eq_min, ← face_abs pos, face_add, et,
          show S - 45 + face pos y = S + face pos y - 45 - 0 by ring]
        exact interval_price_asym C (M := M) le_rfl (by norm_num)
          (by linarith [hnb_band.2.2.1]) (by linarith [hnb_band.2.2.1, C.r_pos]) high m
          (by linarith [C.f_add_r]) (.inl (by linarith)) (by linarith) (.inl low)
      · apply C.fold_cost_plain hy
        rw [C.phi_eq_min, ← face_abs pos, face_add, eu,
          show S - 46 + face pos y = S + face pos y - 45 - 1 by ring]
        exact interval_price_asym C (M := M) (by norm_num) le_rfl
          (by linarith [hnb_band.2.2.1]) (by linarith [hnb_band.2.2.1, C.r_pos]) high m
          (by linarith [C.f_add_r]) (.inl (by linarith)) (by linarith) (.inl low)
    rcases le_total (a + C.f) S with z | z
    · have hp := (R.controlled hs).path
      have finish' (y : ℝ) (hy : C.Suffix (R.idx + 1) (foldOut R.row (!b)) y)
          (hc : C.gap C.n s y ≤ Nval - (|s| + C.A s - M)) : R.FoldBoundary2 t u 20 20 := by
        apply pay y hy (by linarith [(face_strip pos hy.2).bounds])
        rw [gap, abs_le, es'] at hc
        cases pos
        · simp only [face, Bool.false_eq_true, ite_false] at es ⊢
          simp only [own, A, ite_eq_left (show 0 < s by linarith)] at hc; linarith
        simp only [face, ite_true] at es ⊢
        simp only [own, A, ite_eq_right (show ¬ 0 < s by linarith)] at hc; linarith
      rcases C.fold_walk R.hi s hz (K := |s| + C.A s - M) (by linarith [C.A_bounds s, le_max_left (a + C.f) (tau R.row + C.r)]) with
        hm | ⟨y, hy, hu'⟩ | ⟨hg, hw, y, hy, hu'⟩
      · have e := C.fold_bridge (C.bridge_step R.hi hp (!b)) hm
        change C.Phi (s + C.own s C.n) < a + (|s| + C.A s - M) at e
        rw [C.phi_eq_min, C.own_end hs.1, min_lt_iff] at e
        rcases e with e | e <;> exfalso <;> linarith [C.A_bounds s, C.f_lt, C.f_add_r, le_max_left (a + C.f) (tau R.row + C.r)]
      · exact finish' y hy hu'
      have hown : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
      have hgap : C.gap R.idx s (R.input s) ≤ Hval + 20 :=
        (abs_sub _ _).trans (by linarith [C.budget_ge])
      have hsz : |(C.body[R.idx]'R.hi).size - Hval| ≤ 20 := hd
      have hm3' : (C.body[R.idx]'R.hi).size - Hval + C.r ≤ M := le_max_right (a + C.f) (tau R.row + C.r)
      exact finish' y hy (C.fold_translated_sharp (M := M) (by linarith [le_max_left (a + C.f) (tau R.row + C.r), hnb_band.1, C.budget_ge])
        R.hi hs.1 hp (!b) hz ⟨(abs_le.mp hsz).1, by linarith [(abs_le.mp hsz).2]⟩
        (by linarith [hm3'])
        (by change a ≤ 20; linarith) hnb_band.2.2.2.2.1
        (by change C.gap R.idx s (R.input s) + a ≤ _; linarith [C.A_bounds s, C.f_lt, le_max_left (a + C.f) (tau R.row + C.r)])
        hg hw hu')
    · let K := a + C.f + C.A t - S
      have at' := C.A_bounds t
      have same : C.own u = C.own t ∧ C.A u = C.A t := by
        unfold own A
        cases pos
        · simp only [face, Bool.false_eq_true, ite_false] at et eu
          simp only [ite_eq_right (show ¬ 0 < t by linarith), ite_eq_right (show ¬ 0 < u by linarith), and_self]
        simp only [face, ite_true] at et eu
        simp only [ite_eq_left (show 0 < t by linarith), ite_eq_left (show 0 < u by linarith), and_self]
      have pt_ref : Qval - 20 + K ≤ C.Phi (t + C.own t C.n) := by
        rw [C.phi_eq_min, C.own_end ht.1, ← face_abs pos, et, abs_of_neg (by linarith : S - 45 < 0), le_min_iff]
        unfold K; constructor <;> linarith [C.f_add_r, C.f_lt]
      have pu_ref : Qval - 20 + K ≤ C.Phi (u + C.own u C.n) := by
        rw [C.phi_eq_min, C.own_end hu.1, ← face_abs pos, eu, abs_of_neg (by linarith : S - 46 < 0), same.2, le_min_iff]
        unfold K; constructor <;> linarith [C.f_add_r, C.f_lt]
      rw [same.1] at pu_ref
      rcases C.fold_walk R.hi t hz (K := K) (by unfold K; linarith [C.f_lt]) with
        hm | ⟨y, hy, e⟩ | ⟨hg, _⟩
      · exact fin ⟨_, _, hm, pt_ref⟩ ⟨_, _, hm, pu_ref⟩
      · have hlo : -90 + C.f + a ≤ S + face pos y := by
          rw [gap, abs_le] at e; unfold K at e
          cases pos
          · simp only [face, Bool.false_eq_true, ite_false] at et ⊢
            simp only [own, A, ite_eq_right (show ¬ 0 < t by linarith)] at e; linarith
          simp only [face, ite_true] at et ⊢
          simp only [own, A, ite_eq_left (show 0 < t by linarith)] at e; linarith
        exact pay y hy hlo (by linarith [(face_strip pos hy.2).bounds, le_max_left (a + C.f) (tau R.row + C.r)])
      have near := fold_ref_near20 hd (!b) (t := t) (by unfold K at hg; linarith [C.f_lt])
      have hpath := (C.own t).drop R.idx R.hi.le
      exact ⟨_, hpath.start, by linarith, by linarith,
        C.fold_cost_plain hpath (by unfold K at pt_ref; linarith [pt_ref, at'.1]),
        by rw [← same.1]; exact C.fold_cost_plain ((C.own u).drop R.idx R.hi.le) (by rw [same.1]; unfold K at pu_ref; linarith [pu_ref, at'.1])⟩
  exact divide_direct ht (by linarith) (by linarith) (by rw [htu, hf_lt1.2.1]; norm_num) hfb

private theorem divide_labels (R : C.RowMark) (pos : Bool) {s t u S : ℝ}
    (hd : k R.row ≤ 20) (tuned : tau R.row ≤ 17 + C.f / 2) (twice : tau R.row ≤ 16 + 2 * C.f)
    (hs : Mesh s) (ht : Mesh t) (hu : Mesh u) (hint : ∃ n : ℤ, s = n)
    (mag : 7 ≤ S ∧ S ≤ 38) (p : |R.input s| < tau R.row - (C.trialBudget - 4))
    (es : face pos s = S) (et : face pos t = S - 45) (eu : face pos u = S - 46) :
    Divided R t u := by
  have hD0_ge : 16.5 ≤ C.trialBudget - 4 := by linarith [C.budget_ge]
  have hi : 16 < tau R.row ∧ tau R.row ≤ 18 := by
    constructor <;> linarith [abs_nonneg (R.input s), C.f_lt]
  have htu : |u - t| = 1 := by
    rw [← face_abs_sub pos, eu, et]
    norm_num
  obtain ⟨c, r⟩ := prices R pos S mag hi
  have j := high_prices R pos S mag hi
  have overlap (b : Bool) (a : ¬ away R pos b S upperRisk)
      (d : ¬ away R pos (!b) S reverseRisk) : Divided R t u := by
    have h18_21 : 18 < S ∧ S < 21 := by
      unfold away at a d
      push Not at a d
      obtain ⟨x, hx, ex⟩ := a
      obtain ⟨y, hy, ey⟩ := d
      unfold upperRisk at ex
      unfold reverseRisk at ey
      constructor <;> linarith [(face_strip pos hx.2).bounds, (face_strip pos hy.2).bounds]
    have hS_int : S = 19 ∨ S = 20 := by
      obtain ⟨n, rfl⟩ := hint
      have hSn : ∃ m : ℤ, S = (m : ℝ) := by
        cases pos
        · exact ⟨n, by simpa [face] using es.symm⟩
        · exact ⟨-n, by simpa [face] using es.symm⟩
      obtain ⟨m, rfl⟩ := hSn
      have h1 : (18 : ℤ) < m := by exact_mod_cast h18_21.1
      have h2 : m < (21 : ℤ) := by exact_mod_cast h18_21.2
      rcases (show m = 19 ∨ m = 20 by omega) with rfl | rfl <;> [left; right] <;> norm_num
    obtain ⟨Pt, Pu, hp1, hq1, hpq1, hfb⟩ :=
      double_end R pos b hd tuned hs ht hu hS_int hD0_ge p es et eu a d
    exact divide_direct ht hp1 hq1 (by rw [htu]; exact hpq1) hfb
  by_cases w : ∃ b, awayEnds R pos b S
  case neg =>
    push Not at w
    rcases r with r | r
    · have m : ¬ away R pos true S upperRisk := fun h => w true ⟨r, h⟩
      exact overlap true m (fun h => w false ⟨h, j.resolve_left m⟩)
    have m : ¬ away R pos false S upperRisk := fun h => w false ⟨r, h⟩
    exact overlap false m (fun h => w true ⟨h, j.resolve_right m⟩)
  obtain ⟨b, hb⟩ := w
  have hb_band := displacement_band R le_rfl p tuned twice b
  have hnb_band := displacement_band R le_rfl p tuned twice (!b)
  have htb_cases : (C.f ≤ 5 / 3 ∧ C.threshold = 41 ∧ C.trialBudget = 41 / 2) ∨
      (5 / 3 < C.f ∧ C.threshold = 42 - C.r ∧ C.trialBudget = 21 - C.r / 2) := by
    by_cases hf : C.f ≤ 5 / 3
    · left; refine ⟨hf, ?_, ?_⟩
      · unfold threshold; exact ite_eq_left hf
      · unfold trialBudget threshold; rw [ite_eq_left hf]
    · right; refine ⟨lt_of_not_ge hf, ?_, ?_⟩
      · unfold threshold; exact ite_eq_right hf
      · unfold trialBudget threshold; rw [ite_eq_right hf]; ring
  by_cases bc : away R pos b S centralRisk
  · by_cases hsmall : displacement R s b + 2 * C.r ≤ C.trialBudget
    · exact divide_labels_central_small R pos b hd tuned twice hs ht hu mag p es et eu hi htu hb bc hsmall
    · exact divide_labels_central_large R pos b hd tuned twice hs ht hu mag p es et eu htu (lt_of_not_ge hsmall)
  have c' : away R pos (!b) S centralRisk := by
    cases b
    · exact c.resolve_right bc
    exact c.resolve_left bc
  rcases split_budget C.f_pos C.f_lt C.f_add_r htb_cases rfl tuned twice hb_band.1 hnb_band.1 hb_band.2.2.2.2.2 with
    ⟨h1a, h1b, h1c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨m, hm0, hm1, hba, hbb, hbc, hna, hnb, hnc⟩
  · have hcov := cover_central R pos (!b) hd tuned twice hs ht hu mag le_rfl p es
      (by linarith) (by linarith) le_rfl le_rfl (by norm_num) c'
    exact divide_direct ht h1a h1b (by rw [htu]; exact h1c) hcov
  · have hcov := cover_ends R pos b hd tuned twice hs ht hu mag le_rfl p es
      (by linarith) (by linarith) le_rfl le_rfl (by norm_num) hb
    exact divide_direct ht h2a h2b (by rw [htu]; exact h2c) hcov
  · let v := face pos (S - 45 - m)
    have hv : Mesh v := face_mesh pos (by
      unfold Label
      rw [abs_of_neg (by linarith : S - 45 - m < 0)]
      constructor <;> linarith)
    have ev : face pos v = S - 45 - m := face_twice _ _
    have inside : (t ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ t) := by
      cases pos
      · simp only [face, Bool.false_eq_true, ite_false] at et eu ev
        right; constructor <;> linarith
      simp only [face, ite_true] at et eu ev
      left; constructor <;> linarith
    have hvt : |v - t| = m := by
      rw [← face_abs_sub pos, ev, et, abs_of_nonpos (by linarith : S - 45 - m - (S - 45) ≤ 0)]
      ring
    have huv : |u - v| = 1 - m := by
      rw [← face_abs_sub pos, eu, ev, abs_of_nonpos (by linarith : S - 46 - (S - 45 - m) ≤ 0)]
      ring
    have fb1 := cover_ends R pos b hd tuned twice hs ht hv mag le_rfl p es
      (by linarith) ev le_rfl hm1 hm0 hb
    obtain ⟨y2, hy2, np2, nq2, a2, d2⟩ := cover_central R pos (!b) hd tuned twice hs hv hu mag
      le_rfl p es ev (by linarith) hm0 le_rfl hm1 c'
    refine ⟨v, _, _, _, _, hv, inside, hba, hbb, by rw [hvt]; exact hbc,
      hnb, hna, by rw [huv, add_comm]; exact hnc, fb1, ⟨y2, hy2, nq2, np2, d2, a2⟩⟩


private theorem near_before_extremes {rs : List Row} {x y D : ℝ}
    (hs : ∀ a ∈ rs, a.size ≤ Nval) (h0 : |x - y| < Nval - D)
    (he : Nval - D < |(Walk.forward rs x).z - (Walk.forward rs y).z|) :
    ∃ j ≤ rs.length, |Walk.forward rs x j - Walk.forward rs y j| ≤ D := by
  by_contra! hn
  have upper (j : ℕ) (hj : j ≤ rs.length) :
      |Walk.forward rs x j - Walk.forward rs y j| < Nval - D := by
    induction j with
    | zero => rwa [Walk.forward_start, Walk.forward_start]
    | succ j ih =>
      rw [(Walk.forward rs x).step j hj, (Walk.forward rs y).step j hj,
          Walk.forward_bit _ j hj, Walk.forward_bit _ j hj]
      exact joint_step_bound (hs _ (List.getElem_mem hj)) (Walk.greedy_mono _)
        (hn j (Nat.le_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  exact (upper rs.length le_rfl).not_ge he.le

private theorem cut_tails (R : C.RowMark) (hd : k R.row ≤ 20) :
    ∃ s P Q : ℝ, (s = -2 ∨ s = 2) ∧ Mesh s ∧
      P ≤ 8 + C.f ∧ Q ≤ 8 + C.f ∧ P + Q ≤ 16 ∧ ((P ≤ 9 ∧ Q ≤ 9) ∨ C.A s ≤ 2) ∧
      C.FoldCost (R.idx + 1) 43 (R.x s) P ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) Q := by
  have hp : Mesh 2 := Half.left.mesh
  have hm : Mesh (-2) := small_mesh false
  let rs := C.body.drop (R.idx + 1)
  let F := Walk.forward rs (R.x 2)
  let G := Walk.forward rs (R.x (-2))
  have hs (a : Row) (ha : a ∈ rs) : a.size ≤ Nval :=
    (C.normalized.sizes a (List.mem_append_left _ (List.mem_of_mem_drop ha))).2
  have hf : F.Legal := (Walk.forward_spec hs (R.prefix_x hp).2).1
  have hg : G.Legal := (Walk.forward_spec hs (R.prefix_x hm).2).1
  have fs : F 0 = R.x 2 := Walk.forward_start _ _
  have gs : G 0 = R.x (-2) := Walk.forward_start _ _
  have fwhole : C.Suffix (R.idx + 1) (R.x 2) F.z := by
    have h := (F.path hf).drop 0 (Nat.zero_le _)
    change Strip (rs.drop 0) (F 0) F.z at h
    rw [List.drop_zero, fs] at h
    exact h
  have gwhole : C.Suffix (R.idx + 1) (R.x (-2)) G.z := by
    have h := (G.path hg).drop 0 (Nat.zero_le _)
    change Strip (rs.drop 0) (G 0) G.z at h
    rw [List.drop_zero, gs] at h
    exact h
  have hfend := C.endpoint_alternative (s := 2) (y := F.z)
    (by simpa using (R.prefix_x hp).append fwhole)
  have hgend := C.endpoint_alternative (s := -2) (y := G.z)
    (by simpa using (R.prefix_x hm).append gwhole)
  rcases hfend with h | hF
  · have hF' := abs_lt.mp h
    refine ⟨2, 8, 4, .inr rfl, hp, by linarith [C.f_pos], by linarith [C.f_pos], by norm_num,
      .inl ⟨by norm_num, by norm_num⟩, C.fold_cost_plain fwhole ?_, C.fold_cost_plain fwhole ?_⟩
    · rw [C.phi_eq_min, abs_of_pos (by linarith [C.r_lt] : 0 < 43 + F.z), le_min_iff]
      constructor <;> linarith [C.r_lt, C.f_lt, C.f_add_r]
    · rw [C.phi_eq_min, abs_of_neg (by linarith [C.r_lt] : -43 + F.z < 0), le_min_iff]
      constructor <;> linarith [C.r_lt, C.f_lt, C.f_add_r]
  rcases hgend with h | hG
  · have hG' := abs_lt.mp h
    refine ⟨-2, 4, 8, .inl rfl, hm, by linarith [C.f_pos], by linarith [C.f_pos], by norm_num,
      .inl ⟨by norm_num, by norm_num⟩, C.fold_cost_plain gwhole ?_, C.fold_cost_plain gwhole ?_⟩
    · rw [C.phi_eq_min, abs_of_pos (by linarith [C.r_lt] : 0 < 43 + G.z), le_min_iff]
      constructor <;> linarith [C.r_lt, C.f_lt, C.f_add_r]
    · rw [C.phi_eq_min, abs_of_neg (by linarith [C.r_lt] : -43 + G.z < 0), le_min_iff]
      constructor <;> linarith [C.r_lt, C.f_lt, C.f_add_r]
  have ftop : Hval - 2 - C.f < F.z := by
    rcases lt_abs.mp hF with h | h <;> linarith [fwhole.2.bounds, C.f_lt]
  have gsharp : G.z < -Hval + 2 + C.f := by
    rcases lt_abs.mp hG with h | h <;> linarith [gwhole.2.bounds, C.f_lt]
  by_cases hA2 : C.A 2 ≤ 2
  · let D := 4 + Hval + G.z
    have hD : D < 6 + C.f := by unfold D; linarith
    have h0 : |R.x 2 - R.x (-2)| < Nval - D := by
      have h := R.distance hp hm
      unfold W at h
      linarith [C.f_lt]
    have hfinal : Nval - D < |F.z - G.z| := by
      unfold D
      linarith [le_abs_self (F.z - G.z), C.f_lt]
    obtain ⟨j, hj, hnear⟩ := near_before_extremes hs h0 hfinal
    have hf' : Strip (rs.take j) (R.x 2) (F j) := by
      rw [← fs]
      exact (F.path hf).take j hj
    have hg' : Strip (rs.drop j) (G j) G.z := (G.path hg).drop j hj
    refine ⟨2, 8 + C.f, 2 + C.f, .inr rfl, hp, le_rfl, by norm_num, by linarith [C.f_lt], .inr hA2,
      ⟨_, D, ⟨_, _, _, _, (List.take_append_drop j rs).symm, hf', hg', hnear⟩, ?_⟩,
      C.fold_cost_plain fwhole ?_⟩
    · rw [C.phi_eq_min, abs_of_neg (by linarith [C.f_lt] : 43 + G.z < 0), le_min_iff]
      unfold D
      constructor <;> linarith [gwhole.2.bounds, C.f_lt, C.r_lt, C.f_add_r]
    · rw [C.phi_eq_min, abs_of_pos (by linarith [C.f_lt] : 0 < -43 + F.z), le_min_iff]
      constructor <;> linarith [fwhole.2.bounds, C.f_lt, C.r_lt, C.f_add_r]
  · have hAm2 : C.A (-2) ≤ 2 := by
      have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2 * C.f := C.total_deficit
      norm_num [A] at hA2 ⊢
      linarith [C.f_lt]
    let D := 4 + Hval - F.z
    have hD : D < 6 + C.f := by unfold D; linarith
    have h0 : |R.x (-2) - R.x 2| < Nval - D := by
      have h := R.distance hm hp
      unfold W at h
      linarith [C.f_lt]
    have hfinal : Nval - D < |G.z - F.z| := by
      unfold D
      linarith [neg_le_abs (G.z - F.z), C.f_lt]
    obtain ⟨j, hj, hnear⟩ := near_before_extremes hs h0 hfinal
    have hg' : Strip (rs.take j) (R.x (-2)) (G j) := by
      rw [← gs]
      exact (G.path hg).take j hj
    have hf' : Strip (rs.drop j) (F j) F.z := (F.path hf).drop j hj
    refine ⟨-2, 2 + C.f, 8 + C.f, .inl rfl, hm, by norm_num, le_rfl, by linarith [C.f_lt], .inr hAm2,
      C.fold_cost_plain gwhole ?_,
      ⟨_, D, ⟨_, _, _, _, (List.take_append_drop j rs).symm, hg', hf', hnear⟩, ?_⟩⟩
    · rw [C.phi_eq_min, abs_of_neg (by linarith [C.f_lt] : 43 + G.z < 0), le_min_iff]
      constructor <;> linarith [gwhole.2.bounds, C.f_lt, C.r_lt, C.f_add_r]
    · rw [C.phi_eq_min, abs_of_pos (by linarith [C.f_lt] : 0 < -43 + F.z), le_min_iff]
      unfold D
      constructor <;> linarith [fwhole.2.bounds, C.f_lt, C.r_lt, C.f_add_r]

private theorem cut_inverse (pos : Bool) {R : C.RowMark} (high : 8 < tau R.row)
    (hl : R.row.size < R.excGap pos) :
    R.x (small pos) = R.input (small pos) + R.row.step (!pos) ∧
    ∀ b : Bool, InStrip (R.x (small pos) - R.row.step b) := by
  have ph : |p0 R.row| ≤ tau R.row := (p0_abs _).trans (max_le le_rfl (by linarith))
  have hsmall := (R.mem (small_mesh pos)).bounds
  have hlarge := (R.mem (large_mesh pos)).bounds
  unfold RowMark.excGap at hl
  rw [abs_le] at ph
  unfold tau at ph
  have e : projBit R.row (R.input (small pos)) = (!pos) := by
    unfold projBit
    cases pos
    · simp only [face, Bool.false_eq_true, ite_false] at hl
      exact decide_eq_true (by linarith)
    simp only [face, ite_true] at hl
    exact decide_eq_false (by linarith)
  rw [RowMark.x, projVal, e]
  refine ⟨rfl, fun b => ?_⟩
  rw [InStrip, abs_le]
  unfold Row.size at hl
  cases pos <;> cases b <;>
    simp only [Bool.not_true, Bool.not_false, face, Bool.false_eq_true, ite_false, ite_true,
      Row.step_up, Row.step_down] at hl ⊢ <;>
    constructor <;> linarith [R.row.hu, R.row.hv]

private theorem long_cut {R : C.RowMark} (pos : Bool) (high : 8 < tau R.row)
    (hl : R.row.size < R.excGap pos) {z y : ℝ}
    (hy : C.Suffix (R.idx + 1) z y) (ho : C.Outer (small (!pos)) y)
    (hg : |R.input (large pos) + R.row.step pos - z| ≤ R.row.size) :
    C.FoldCost (R.idx + 1) 43 (R.x (small pos)) (8 + C.f) ∧
    C.FoldCost (R.idx + 1) (-43) (R.x (small pos)) (8 + C.f) := by
  have hs := small_mesh pos
  have hface : face pos (large (!pos)) = Qval - 2 := by
    cases pos <;> norm_num [face, large, Qval]
  have hb := (face_strip pos hy.2).bounds
  unfold Outer at ho
  rw [← face_abs pos, face_add, face_other] at ho
  have top : Hval - 2 - C.f < face pos y := by
    rcases lt_abs.mp ho with h | h <;> linarith [C.f_lt]
  let D := 4 + Hval - face pos y
  have d : D < 6 + C.f := by unfold D; linarith
  have a := C.fixed_main R.hi.le hs (large_mesh pos)
  rw [exc_rho] at a
  have bound : |R.excGap pos| < Nval - qval + 8 := by rw [R.abs_excGap]; exact a.2
  have hd : |R.x (small pos) - z| < Nval - D := by
    have h := abs_sub_le (R.x (small pos)) (R.input (large pos) + R.row.step pos) z
    have e : |R.x (small pos) - (R.input (large pos) + R.row.step pos)| = R.excGap pos - R.row.size := by
      rw [(cut_inverse pos high hl).1, ← face_abs_sub pos, face_add, face_add]
      unfold RowMark.excGap at hl ⊢
      rw [abs_of_neg (by linarith [face_step pos R.row])]
      linarith [face_step pos R.row]
    rw [e] at h
    linarith [le_abs_self (R.excGap pos), C.f_lt]
  have endpoint {x : ℝ} (hx : C.Suffix (R.idx + 1) (R.x (small pos)) x) :
      |face pos x| ≤ 4 ∨ face pos x < -Hval + 4 := by
    have h := C.endpoint_alternative (s := small pos) (y := x)
      (by simpa using (R.prefix_x hs).append hx)
    have m := (face_strip pos hx.2).bounds
    rcases h with h | h
    · rw [← face_abs pos, face_add, face_small, abs_lt] at h
      left; rw [abs_le]; constructor <;> linarith [C.r_lt]
    rw [← face_abs pos, face_add, face_small] at h
    right; rcases lt_abs.mp h with h | h <;> linarith [C.f_lt]
  have first : C.FoldCost (R.idx + 1) (large pos) (R.x (small pos)) (8 + C.f) := by
    rcases cut_follow R.hi (R.legal hs) hy hd with h | ⟨x, hx, hxy⟩
    · refine ⟨_, D, h, ?_⟩
      rw [C.phi_eq_min, ← face_abs pos, face_add, face_large,
        abs_of_pos (show 0 < -Qval + 2 + face pos y by linarith [C.f_lt])]
      unfold D
      apply le_min <;> linarith [C.f_lt, C.r_lt, C.f_add_r]
    have h : |face pos x| ≤ 4 := by
      rcases endpoint hx with h | h
      · exact h
      rw [← face_abs_sub pos, abs_lt] at hxy
      unfold D at hxy
      linarith
    rw [abs_le] at h
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min, ← face_abs pos, face_add, face_large,
      abs_of_neg (show -Qval + 2 + face pos x < 0 by linarith)]
    apply le_min <;> linarith [C.f_pos, C.r_lt]
  have second : C.FoldCost (R.idx + 1) (large (!pos)) (R.x (small pos)) (8 + C.f) := by
    obtain ⟨x, hx⟩ := C.continue_strip R.hi (show InStrip (R.x (small pos)) from R.legal hs)
    have m := (face_strip pos hx.2).bounds
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min, ← face_abs pos, face_add, hface]
    rcases endpoint hx with h | h
    · rw [abs_le] at h
      rw [abs_of_pos (show 0 < Qval - 2 + face pos x by linarith)]
      apply le_min <;> linarith [C.f_pos, C.r_lt]
    rw [abs_of_neg (show Qval - 2 + face pos x < 0 by linarith)]
    apply le_min <;> linarith [C.f_pos, C.r_lt]
  cases pos
  · norm_num [large, Qval] at first second
    exact ⟨second, first⟩
  norm_num [large, Qval] at first second
  exact ⟨first, second⟩

private theorem low_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (hs : Mesh s) (ht : Mesh t) (hu : Mesh u) (et : |s - t| = Qval) (eu : |s - u| = Qval + 1)
    (h : |s| ≤ 7) (h12 : 12 + 2 * C.r < tau R.row) (pp : |R.input s| < 3.5) :
    R.FoldBoundary t u 15 := by
  have h8 : 8 < tau R.row := by linarith [C.r_pos]
  obtain ⟨pos, hl, z, y, hy, ho, hg, hd⟩ := B.extra_strip_wide hexit h8 h12
  have low : R.row.size + Qval - 10 < R.excGap pos := by
    by_contra! o
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hd
  obtain ⟨x, hx, lo, e⟩ := R.follow_large pos hl hy ho hg hd
  have px : 30 ≤ C.Phi (s + x) := by
    have m := (face_strip pos hx.2).bounds
    have v : 41 < |x| ∧ |x| < 51 := by
      rw [← face_abs pos]
      rcases e with e | e
      · rw [← face_abs pos, face_add, face_large, abs_lt] at e
        rw [abs_of_pos (by linarith [C.r_lt] : 0 < face pos x)]
        constructor <;> linarith [C.r_lt]
      unfold Outer at e
      rw [← face_abs pos, face_add, face_large] at e
      rcases lt_abs.mp e with j | j
      · exfalso; linarith [C.f_lt]
      rw [abs_of_neg (by linarith [C.f_lt] : face pos x < 0)]
      constructor <;> linarith [C.f_lt]
    rw [C.phi_eq_min, le_min_iff]
    have g := abs_sub_abs_le_abs_sub x (-s)
    rw [abs_neg, sub_neg_eq_add, add_comm x s] at g
    constructor <;> linarith [abs_add_le s x, C.r_lt, C.f_lt]
  have hin : Inward (R.input (large pos)) (R.input s) pos := by
    have m := (R.mem (small_mesh pos)).bounds
    unfold RowMark.excGap at low
    unfold tau at h12
    rw [abs_lt] at pp
    cases pos <;> simp only [face, Inward, Bool.false_eq_true, ite_true, ite_false] at low ⊢ <;>
      linarith [C.r_pos]
  have g := C.splice (C.bridge_step R.hi (R.controlled hs).path (!pos)) hx
  change C.Phi (s + x) <
    |R.input s + R.row.step (!pos) - (R.input (large pos) + R.row.step pos)| at g
  rw [bridge_distance R.row hin] at g
  have ch : |R.input (large pos)| < R.row.size - 26.5 := by
    have l := abs_sub_abs_le_abs_sub (R.input (large pos)) (R.input s)
    rw [abs_sub_comm] at l
    unfold tau at h12
    rcases lt_abs.mp g with g | g <;>
      linarith [abs_sub (R.input s) (R.input (large pos)),
        show |R.input (large pos)| ≤ Hval from R.mem (large_mesh pos), C.r_pos]
  have near : Hval - Qval + 15 ≤ |R.input (small pos)| := by
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),
      le_abs_self (R.excGap pos), R.abs_excGap pos]
  obtain ⟨a, b⟩ := long_cut pos h8 hl hy ho hg
  have cost (v : ℝ) (hv : Mesh v) (e : Qval ≤ |s - v|) :
      C.FoldCost R.idx v (R.input (small pos)) 15 := by
    apply C.fold_cost_prepend R.hi (R.mem (small_mesh pos)) (!pos)
    rw [← (cut_inverse pos h8 hl).1]
    have l := abs_sub s v
    have m := hv.1.2
    rcases le_total 0 v with j | j
    · rw [abs_of_nonneg j] at l m
      exact C.fold_cost_weaken (C.fold_cost_shift a (s := v) (D := 5)
        (by rw [abs_le]; constructor <;> linarith)) (by linarith [C.f_lt])
    rw [abs_of_nonpos j] at l m
    exact C.fold_cost_weaken (C.fold_cost_shift b (s := v) (D := 5)
      (by rw [abs_le]; constructor <;> linarith)) (by linarith [C.f_lt])
  exact ⟨_, R.mem (small_mesh pos), near, cost _ ht et.ge, cost _ hu (by linarith)⟩

private theorem high_pair (hexit : B.exitMark = .row R.idx R.hi R.marked)
    {s t u : ℝ} (hs : Mesh s) (ht : |t| ≤ 7) (hu : |u| ≤ 7)
    (h : 39 ≤ |s|) (p : |R.input s| < tau R.row - 16) : R.FoldBoundary t u 16 := by
  have high : 16 < tau R.row := by linarith [abs_nonneg (R.input s)]
  have pp : |R.input s| < 2 := by linarith [B.exit_eighteen hexit]
  have hh : Hval + 16 < R.row.size := by unfold tau at high; linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease (R := R) hexit hh
  obtain ⟨z, y, hy, ho, hg, hd⟩ := B.extra_strip hexit hh pos hl
  have low : R.row.size + Qval - 10 < R.excGap pos := by
    by_contra! o
    exact R.no_large_decrease pos hl (by linarith [C.f_lt]) hy ho hg hd
  have near : Hval - Qval + 16 ≤ |R.input (large pos)| := by
    have ms := R.mem (small_mesh pos)
    have mt := R.mem (small_mesh (!pos))
    have ls := (face_strip pos ms).bounds
    have lt := (face_strip pos mt).bounds
    have mx := hs.1.2
    rw [← face_abs pos s] at h mx
    rw [← face_abs pos]
    apply le_trans _ (le_abs_self _)
    unfold RowMark.excGap at low
    rcases le_abs.mp h with e | e
    · have cross : small pos * s ≤ 0 := by
        cases pos <;> norm_num [small, face] at e ⊢ <;> linarith
      have rho₀ : 41 ≤ rho (small pos - s) := by
        rw [rho_eq_abs, ← face_abs_sub pos, face_small, abs_of_neg (by linarith : -2 - face pos s < 0)]
        · linarith
        rw [← face_abs_sub pos, face_small, abs_of_neg (by linarith : -2 - face pos s < 0)]
        linarith [le_abs_self (face pos s)]
      have hc := C.opposite_bridge R.hi C.main_valid (R.controlled hs)
        (R.controlled (small_mesh pos)) (C.main_budget (small_mesh pos).1) (C.main_budget hs.1) cross
      change _ < |(|R.input s - R.input (small pos)| - R.row.size)| at hc
      have b : |R.input s - R.input (small pos)| < R.row.size - 33 := by
        rcases lt_abs.mp hc with d | d <;> linarith [abs_sub (R.input s) (R.input (small pos)),
          show |R.input (small pos)| ≤ Hval from ms]
      have g := abs_sub_abs_le_abs_sub (R.input (small pos)) (R.input s)
      rw [abs_sub_comm] at g
      linarith [neg_le_abs (face pos (R.input (small pos))), face_abs pos (R.input (small pos))]
    have rho₀ : 41 ≤ rho (small (!pos) - s) := by
      rw [rho_eq_abs, ← face_abs_sub pos, face_other, abs_of_pos (by linarith : 0 < 2 - face pos s)]
      · linarith
      rw [← face_abs_sub pos, face_other, abs_of_pos (by linarith : 0 < 2 - face pos s)]
      linarith [neg_le_abs (face pos s)]
    have g : rho (small (!pos) - s) - 8 < |R.input (small (!pos)) - R.input s| :=
      (C.fixed_main R.hi.le (small_mesh _) hs).1
    have a := R.anti_exit hh (!pos)
    rw [Bool.not_not, ← face_abs_sub pos] at a
    have h₀ : 31 < |face pos (R.input (small (!pos)))| := by
      rw [face_abs]
      linarith [abs_sub (R.input (small (!pos))) (R.input s)]
    have d := B.exit_eighteen hexit
    unfold tau at d
    rcases lt_abs.mp h₀ with u | u <;> rcases lt_abs.mp a.1 with v | v <;> linarith [abs_lt.mp a.2]
  obtain ⟨x, hx, lo, e⟩ := R.follow_large pos hl hy ho hg hd
  have bounds : 41 < |x| ∧ |x| < 51 := by
    rw [← face_abs pos]
    rcases e with e | e
    · rw [← face_abs pos, face_add, face_large, abs_lt] at e
      rw [abs_of_pos (by linarith [C.r_lt] : 0 < face pos x)]
      constructor <;> linarith [C.r_lt]
    unfold Outer at e
    rw [← face_abs pos, face_add, face_large] at e
    rcases lt_abs.mp e with j | j
    · exfalso; linarith [C.f_lt, (face_strip pos hx.2).bounds]
    rw [abs_of_neg (by linarith [C.f_lt] : face pos x < 0)]
    constructor <;> linarith [C.f_lt]
  have cost (v : ℝ) (hv : |v| ≤ 7) : C.FoldCost R.idx v (R.input (large pos)) 16 := by
    apply C.fold_cost_prepend R.hi (R.mem (large_mesh pos)) pos
    apply C.fold_cost_plain hx
    rw [C.phi_eq_min, le_min_iff]
    have g := abs_sub_abs_le_abs_sub x (-v)
    rw [abs_neg, sub_neg_eq_add, add_comm x v] at g
    constructor <;> linarith [abs_add_le v x, C.r_lt, C.f_lt]
  exact ⟨_, R.mem (large_mesh pos), near, cost t ht, cost u hu⟩


def TrialDivision (R : C.RowMark) : Prop :=
  ∀ {s t u : ℝ}, Mesh s → Mesh t → Mesh u → (∃ n : ℤ, s = n) → |s - t| = Qval → |s - u| = Qval + 1 →
    4 ≤ |s| → |s| ≤ Qval - 3 → |R.input s| < tau R.row - 16 →
      (∃ P : ℝ, P ≤ 19 ∧ R.FoldBoundary t u P) ∨
      (Middle t u ∧ (tau R.row - |R.input s| ≤ C.trialBudget - 4 ∨ Divided R t u))

private theorem fold_ordinary_pick (division : TrialDivision R)
    (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s t t' : ℝ} (ht : Mesh t) (hu : Mesh t') (hs : Mesh s)
    (hint : ∃ n : ℤ, s = n)
    (heq : |s - t| = Qval) (he : |t' - t| ≤ 1) (hs3 : 3 ≤ |s|)
    (hu' : |s - t'| = Qval + 1) (b : Bool) :
    B.FoldPair R.row.size t t' (R.x s - R.row.step b) := by
  have htuned := B.exit_tuned hexit
  have h18 := B.exit_eighteen hexit
  have hst_sum : |s| + |t| = Qval := (fold_antipodes hs.1 ht.1 heq).1
  have hsu_sum : |s| + |t'| = Qval + 1 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at hu'
    rcases hs.1.cases with a | a <;> rcases hu.1.cases with c | c
    · rcases hu' with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
    · rw [abs_of_pos (by linarith : 0 < s), abs_of_neg (by linarith : t' < 0)]
      rcases hu' with e | e <;> linarith
    · rw [abs_of_neg (by linarith : s < 0), abs_of_pos (by linarith : 0 < t')]
      rcases hu' with e | e <;> linarith
    · rcases hu' with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
  have hs_int : |s| = 3 ∨ (4 ≤ |s| ∧ |s| ≤ 42) ∨ |s| = 43 := by
    obtain ⟨n, rfl⟩ := hint
    have h1 : (3 : ℤ) ≤ |n| := by exact_mod_cast hs3
    have h2 : |n| ≤ (43 : ℤ) := by exact_mod_cast (show |(n : ℝ)| ≤ 43 by linarith [hs.1.2])
    rcases (show |n| = 3 ∨ (4 ≤ |n| ∧ |n| ≤ 42) ∨ |n| = 43 by omega) with e | ⟨e1, e2⟩ | e
    · left; exact_mod_cast e
    · right; left; exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    · right; right; exact_mod_cast e
  have hs_le42_or_43 : |s| ≤ 42 ∨ |s| = 43 := by
    rcases hs_int with e | ⟨_, e⟩ | e
    · left; linarith
    · left; exact e
    · right; exact e
  apply B.fold_ordinary_from hexit hd ht hu hs hs_le42_or_43 heq (by linarith) (.inl hu') _ b
  intro c hx
  have close : |t - t'| ≤ 2 := by rw [abs_sub_comm]; linarith
  have cond : Qval ≤ |s - t'| ∧ |s - t'| ≤ Qval + 2 := by rw [hu']; constructor <;> linarith
  have hp_in := (fold_proj_geometry C R.row hd (R.controlled hs).path.2 c hx).1
  have outside_asym_std (D P Q M : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ 17)
      (hP : P ≤ C.trialBudget) (hQ : Q ≤ C.trialBudget) (hPQ : P + Q ≤ 2 * C.edgeBudget t t')
      (hM : 4 ≤ M) (hdisc : tau R.row - |R.input s| ≤ D)
      (hlarge : D + 2 ≤ |s| →
        (tau R.row ≤ M - C.r ∨ ((0 < s ∧ decide (R.input s ≤ 0) = false) ∨ (s < 0 ∧ decide (R.input s ≤ 0) = true))) ∧
        D + C.f ≤ M ∧ 2 * |s| + 2 * C.A s + D + C.r - M ≤ Hval ∧ M + C.f ≤ P ∧ M + C.f - 1 ≤ Q)
      (hsmall : |s| ≤ D + 2 →
        |s| + C.f ≤ P ∧ |s| + C.f - 1 ≤ Q ∧ D + 2 * C.f ≤ P ∧ D + 2 * C.f - 1 ≤ Q ∧
        D + 2 - 2 * |s| + 2 * C.A t ≤ P ∧ D + 3 - 2 * |s| + 2 * C.A t' ≤ Q)
      (h1t : D + 2 * C.r ≤ P) (h2t : D + 2 ≤ P) (h1u : D + 2 * C.r - 1 ≤ Q) (h2u : D + 3 ≤ Q) :
      (∃ P' Q' : ℝ, P' ≤ C.trialBudget ∧ Q' ≤ C.trialBudget ∧ P' + Q' ≤ 2 * C.edgeBudget t t' ∧
        R.FoldBoundary2 t t' P' Q') ∨ Divided R t t' ∧ |t - t'| ≤ 2 ∧ Middle t t' := by
    left
    refine ⟨P, Q, hP, hQ, hPQ, R.fold_outside_asym (D := D) (P := P) (Q := Q) (M := M) hD0 hD1
      (by linarith [C.budget_le]) (by linarith [C.budget_le]) hM hd hdisc hs ht hu heq cond hs3
      (fun ha => by obtain ⟨a1, a2, a3, a4, a5⟩ := hlarge ha; exact ⟨a1, a2, a3, a4, by rw [hu']; linarith⟩)
      (fun ha => by obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsmall ha
                    exact ⟨a1, by rw [hu']; linarith, a3, by rw [hu']; linarith, by linarith, by rw [hu']; linarith⟩)
      h1t h2t (by rw [hu']; linarith) (by rw [hu']; linarith) c hx⟩
  have cheap_d16 (hce : C.CheapEdge t t' ∨ Middle t t') (hdisc : tau R.row - |R.input s| ≤ 16)
      (hs_le42 : |s| ≤ 42 ∨ C.A s ≤ 2) :
      (∃ P' Q' : ℝ, P' ≤ C.trialBudget ∧ Q' ≤ C.trialBudget ∧ P' + Q' ≤ 2 * C.edgeBudget t t' ∧
        R.FoldBoundary2 t t' P' Q') ∨ Divided R t t' ∧ |t - t'| ≤ 2 ∧ Middle t t' := by
    have hbud : 39 ≤ 2 * C.edgeBudget t t' := by
      rw [edgeBudget, ite_eq_left close]
      rcases hce with h1 | h1 <;> split_ifs <;> linarith
    apply outside_asym_std 16 20 19 (max (16 + C.f) (tau R.row + C.r))
      (by norm_num) (by norm_num) (by linarith [C.budget_ge]) (by linarith [C.budget_ge])
      (by linarith) (by linarith [le_max_left (16 + C.f) (tau R.row + C.r), C.f_pos]) hdisc
    · intro ha
      have hm1 : 16 + C.f ≤ max (16 + C.f) (tau R.row + C.r) := le_max_left _ _
      have hm2 : tau R.row + C.r ≤ max (16 + C.f) (tau R.row + C.r) := le_max_right _ _
      refine ⟨.inl (by linarith), hm1, ?_, ?_, ?_⟩
      · rcases hs_le42 with h42 | hA2
        · linarith [C.A_bounds s, C.f_lt, C.f_add_r, hm1]
        · linarith [hs.1.2, C.A_bounds s, C.f_lt, C.f_add_r, hm1]
      · exact add_le_of_le_sub_right (max_le (by linarith [C.f_lt]) (by linarith [C.f_add_r, C.f_lt]))
      · exact sub_le_iff_le_add.mpr (add_le_of_le_sub_right (max_le (by linarith [C.f_lt]) (by linarith [C.f_add_r, C.f_lt])))
    · intro ha
      have hat := C.A_bounds t
      have hau := C.A_bounds t'
      refine ⟨by linarith [C.f_lt], by linarith [C.f_lt], by linarith [C.f_lt], by linarith [C.f_lt], ?_, ?_⟩
      · by_cases h3 : |s| = 3
        · have hAt2 : C.A t ≤ 2 := by
            rcases hce with hc | hm
            · unfold CheapEdge at hc
              rcases hc with ⟨_, h42⟩ | ⟨h4, _⟩ | ⟨_, h2, _⟩
              · exfalso; linarith [le_max_right |t| |t'|]
              · exfalso; linarith [le_max_left |t| |t'|]
              · exact h2
            · unfold Middle at hm; linarith
          linarith
        · have hs4 : 4 ≤ |s| := by rcases hs_int with e | ⟨e, _⟩ | e <;> [exact (h3 e).elim; exact e; linarith]
          linarith [C.f_lt]
      · by_cases h3 : |s| = 3
        · have hAu2 : C.A t' ≤ 2 := by
            rcases hce with hc | hm
            · unfold CheapEdge at hc
              rcases hc with ⟨_, h42⟩ | ⟨h4, _⟩ | ⟨_, _, h2⟩
              · exfalso; linarith [le_max_right |t| |t'|]
              · exfalso; linarith [le_max_left |t| |t'|]
              · exact h2
            · unfold Middle at hm; linarith
          linarith
        · have hs4 : 4 ≤ |s| := by rcases hs_int with e | ⟨e, _⟩ | e <;> [exact (h3 e).elim; exact e; linarith]
          linarith [C.f_lt]
    · linarith [C.r_lt]
    · norm_num
    · linarith [C.r_lt]
    · norm_num
  have hbud38 : 38 ≤ 2 * C.edgeBudget t t' := by
    rw [edgeBudget, ite_eq_left close]; split_ifs <;> linarith
  rcases hs_int with hs3_eq | ⟨hs4, hs42⟩ | hs43_eq
  ·
    by_cases hce : C.CheapEdge t t'
    · by_cases disc : tau R.row - |R.input s| ≤ 16
      · exact cheap_d16 (.inl hce) disc (.inl (by linarith))
      · left
        exact ⟨15, 15, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith,
          (B.low_pair hexit hs ht hu heq hu' (by linarith) (by linarith [abs_nonneg (R.input s), C.r_lt])
            (by linarith)).to2⟩
    · have hAt_eq : C.A t' = C.A t := by
        unfold A
        have he' := abs_le.mp he
        rcases ht.1.cases with a | a <;> rcases hu.1.cases with d | d
        · simp only [ite_eq_left (by linarith : 0 < t), ite_eq_left (by linarith : 0 < t')]
        · exfalso; linarith [abs_of_pos (by linarith : 0 < t), abs_of_neg (by linarith : t' < 0)]
        · exfalso; linarith [abs_of_neg (by linarith : t < 0), abs_of_pos (by linarith : 0 < t')]
        · simp only [ite_eq_right (by linarith : ¬ 0 < t), ite_eq_right (by linarith : ¬ 0 < t')]
      have hAt_gt2 : 2 < C.A t := by
        by_contra! hle
        apply hce
        right; right
        exact ⟨le_min (by linarith) (by linarith), hle, by linarith⟩
      have hr_lt1 : C.r < 1 := by linarith [(C.A_bounds t).2, C.f_add_r]
      by_cases disc : tau R.row - |R.input s| ≤ 14.5
      · apply outside_asym_std 14.5 18.5 19.5 16.5 (by norm_num) (by norm_num)
          (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by linarith) (by norm_num) disc
        · intro ha; exfalso; linarith
        · intro _
          exact ⟨by linarith [C.f_lt], by linarith [C.f_lt], by linarith [C.f_lt], by linarith [C.f_lt],
            by linarith [(C.A_bounds t).2, C.f_lt], by linarith [(C.A_bounds t').2, C.f_lt]⟩
        · linarith
        · norm_num
        · linarith
        · norm_num
      · left
        exact ⟨15, 15, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith,
          (B.low_pair hexit hs ht hu heq hu' (by linarith) (by linarith [abs_nonneg (R.input s)])
            (by linarith)).to2⟩
  ·
    have hce : C.CheapEdge t t' := .inl ⟨le_min (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
    by_cases disc : tau R.row - |R.input s| ≤ 16
    · exact cheap_d16 (.inl hce) disc (.inl hs42)
    · rcases division hs ht hu hint heq hu' hs4 (by linarith) (by linarith) with ⟨P, hP, f⟩ | ⟨mid, f | f⟩
      · left; exact ⟨P, P, by linarith [C.budget_ge], by linarith [C.budget_ge],
          by rw [edgeBudget, ite_eq_left close]; split_ifs <;> linarith, f.to2⟩
      · let D0 := C.trialBudget - 4
        have hD0_ge : 16.5 ≤ D0 := by unfold D0; linarith [C.budget_ge]
        have hD0_le : D0 ≤ 17 := by unfold D0; linarith [C.budget_le]
        have hbud : C.trialBudget + (C.trialBudget - 1) ≤ 2 * C.edgeBudget t t' := by
          rw [edgeBudget, ite_eq_left close, ite_eq_left mid]
          unfold trialBudget; linarith [C.threshold_le]
        have hM_le : max (D0 + C.f) (tau R.row + C.r) + C.f ≤ C.trialBudget := by
          unfold D0
          have h1 : C.trialBudget - 4 + C.f + C.f ≤ C.trialBudget := by linarith [C.f_lt]
          have h2 : tau R.row + C.r + C.f ≤ C.trialBudget := by
            by_cases hf5 : C.f ≤ 5 / 3
            · have htb : C.trialBudget = 41 / 2 := by unfold trialBudget threshold; rw [ite_eq_left hf5]
              linarith [C.f_add_r]
            · have htb : C.trialBudget = 21 - C.r / 2 := by
                unfold trialBudget threshold; rw [ite_eq_right hf5]; ring
              linarith [C.f_add_r]
          exact add_le_of_le_sub_right (max_le (by linarith) (by linarith))
        apply outside_asym_std D0 C.trialBudget (C.trialBudget - 1) (max (D0 + C.f) (tau R.row + C.r))
          (by linarith) hD0_le le_rfl (by linarith) hbud
          (by linarith [le_max_left (D0 + C.f) (tau R.row + C.r), C.f_pos]) f
        · intro ha
          have hm1 : D0 + C.f ≤ max (D0 + C.f) (tau R.row + C.r) := le_max_left _ _
          have hm2 : tau R.row + C.r ≤ max (D0 + C.f) (tau R.row + C.r) := le_max_right _ _
          have hmid_s : |s| ≤ 38 := by unfold Middle at mid; linarith
          refine ⟨.inl (by linarith), hm1, ?_, hM_le, by linarith⟩
          linarith [C.A_bounds s, C.f_lt, C.f_add_r, hm1]
        · intro ha
          unfold D0 at ha
          have hmid_s : 7 ≤ |s| := by unfold Middle at mid; linarith
          refine ⟨by linarith [C.f_lt], by linarith [C.f_lt],
            by unfold D0; linarith [C.f_lt], by unfold D0; linarith [C.f_lt],
            by unfold D0; linarith [C.A_bounds t, C.f_lt],
            by unfold D0; linarith [C.A_bounds t', C.f_lt]⟩
        · unfold D0; linarith [C.r_lt]
        · unfold D0; linarith
        · unfold D0; linarith [C.r_lt]
        · unfold D0; linarith
      · exact .inr ⟨f, close, mid⟩
  ·
    by_cases hce : C.CheapEdge t t'
    · have hAs2 : C.A s ≤ 2 := by
        have hsame_A : C.A s = C.A (-t) := by
          unfold A
          rcases hs.1.cases with a | a <;> rcases ht.1.cases with d | d
          · exfalso; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hst_sum
            rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq; rcases heq with e | e <;> linarith
          · simp only [ite_eq_left (by linarith : 0 < s), ite_eq_left (by linarith : 0 < -t)]
          · simp only [ite_eq_right (by linarith : ¬ 0 < s), ite_eq_right (by linarith : ¬ 0 < -t)]
          · exfalso; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hst_sum
            rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq; rcases heq with e | e <;> linarith
        rw [hsame_A]
        unfold CheapEdge at hce
        rcases hce with ⟨h3, _⟩ | ⟨_, h2, _⟩ | ⟨h41, _⟩
        · exfalso; linarith [min_le_left |t| |t'|]
        · exact h2
        · exfalso; linarith [min_le_left |t| |t'|]
      by_cases disc : tau R.row - |R.input s| ≤ 16
      · exact cheap_d16 (.inl hce) disc (.inr hAs2)
      · left
        exact ⟨12, 12, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith,
          (B.long_boundary hexit (by linarith) (by linarith) (by norm_num [Qval]; exact hs43_eq)
            (by linarith [abs_nonneg (R.input s)]) (by linarith) (by linarith)).to2⟩
    · rcases le_or_gt (tau R.row) 11.5 with h115 | h115
      · let M := max (11.5 + C.f) (max (tau R.row + C.r) (7.5 + 2 * C.A s + C.r))
        have hM1 : 11.5 + C.f ≤ M := le_max_left _ _
        have hM2 : tau R.row + C.r ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have hM3 : 7.5 + 2 * C.A s + C.r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have hMf : M + C.f ≤ 19 := add_le_of_le_sub_right (max_le (by linarith [C.f_lt])
          (max_le (by linarith [C.f_add_r]) (by linarith [(C.A_bounds s).2, C.f_lt, C.f_add_r])))
        apply outside_asym_std 11.5 19 18 M (by norm_num) (by norm_num)
          (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by linarith)
          (by linarith [C.f_pos]) (by linarith [abs_nonneg (R.input s)])
        · intro _; exact ⟨.inl (by linarith), hM1, by linarith, hMf, by linarith⟩
        · intro ha; exfalso; linarith
        · linarith [C.r_lt]
        · norm_num
        · linarith [C.r_lt]
        · norm_num
      · by_cases hlb : |R.input s| < tau R.row ∧ |R.input s| ≤ 15
        · left
          exact ⟨12, 12, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith,
            (B.long_boundary hexit (by linarith) (by linarith) (by norm_num [Qval]; exact hs43_eq)
              (by linarith) hlb.1 hlb.2).to2⟩
        · have hdisc3 : tau R.row - |R.input s| ≤ 3 := by
            by_cases h15 : |R.input s| ≤ 15
            · have hge : tau R.row ≤ |R.input s| := not_lt.mp (fun h => hlb ⟨h, h15⟩)
              linarith
            · linarith
          rcases le_or_gt (tau R.row) 17.5 with h175 | h175
          · let M := max (3 + C.f) (max (tau R.row + C.r) (-1 + 2 * C.A s + C.r))
            have hM1 : 3 + C.f ≤ M := le_max_left _ _
            have hM2 : tau R.row + C.r ≤ M := (le_max_left _ _).trans (le_max_right _ _)
            have hM3 : -1 + 2 * C.A s + C.r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
            have hMf : M + C.f ≤ 19.5 := add_le_of_le_sub_right (max_le (by linarith [C.f_lt])
              (max_le (by linarith [C.f_add_r]) (by linarith [(C.A_bounds s).2, C.f_lt, C.f_add_r])))
            apply outside_asym_std 3 19.5 18.5 M (by norm_num) (by norm_num)
              (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by linarith)
              (by linarith [C.r_pos]) hdisc3
            · intro _; exact ⟨.inl (by linarith), hM1, by linarith, hMf, by linarith⟩
            · intro ha; exfalso; linarith
            · linarith [C.r_lt]
            · norm_num
            · linarith [C.r_lt]
            · norm_num
          · have h15_gt : 15 < |R.input s| := by
              by_contra! hle
              exact hlb ⟨by linarith, hle⟩
            by_cases hbr3 : (0 < s ∧ decide (R.input s ≤ 0) = false) ∨ (s < 0 ∧ decide (R.input s ≤ 0) = true)
            · apply outside_asym_std 3 19 18 16 (by norm_num) (by norm_num)
                (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by linarith)
                (by norm_num) hdisc3
              · intro _
                exact ⟨.inr hbr3, by linarith [C.f_lt], by linarith [(C.A_bounds s).2, C.f_lt, C.r_lt],
                  by linarith [C.f_lt], by linarith [C.f_lt]⟩
              · intro ha; exfalso; linarith
              · linarith [C.r_lt]
              · norm_num
              · linarith [C.r_lt]
              · norm_num
            · have hsame : (0 < s ∧ decide (R.input s ≤ 0) = true) ∨ (s < 0 ∧ decide (R.input s ≤ 0) = false) := by
                rcases hs.1.cases with a | a
                · cases hb : decide (R.input s ≤ 0)
                  · exact (hbr3 (.inl ⟨by linarith, hb⟩)).elim
                  · exact .inl ⟨by linarith, rfl⟩
                · cases hb : decide (R.input s ≤ 0)
                  · exact .inr ⟨by linarith, rfl⟩
                  · exact (hbr3 (.inr ⟨by linarith, hb⟩)).elim
              left
              exact ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge], by linarith,
                (B.extreme_outside_follow hexit hd hs (by linarith) (by linarith) hs43_eq h175 h15_gt c hx hsame).to2⟩

private theorem zero_source (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (high : 8 < tau R.row) :
    ∃ pos, R.row.size < R.excGap pos ∧ ∃ x,
      C.Suffix (R.idx + 1) (R.x (large pos)) x ∧
      -Qval - 8 ≤ face pos x ∧ (|large pos + x| < C.r ∨ C.Outer (large pos) x) := by
  have hh : Hval + 8 < R.row.size := by unfold tau at high; linarith
  have recovered (q : Bool) (hc : R.TurnRecovers (large q)) : ∃ x,
      C.Suffix (R.idx + 1) (R.x (large q)) x ∧ -Qval - 8 ≤ face q x ∧
      (|large q + x| < C.r ∨ C.Outer (large q) x) := by
    obtain ⟨x, hx, ctl⟩ := hc
    have hp := R.prefix_x (large_mesh q)
    have run : Strip C.body (C.w + large q) x := by simpa using hp.append hx
    have hb := C.main_budget (large_mesh q).1
    have ha := C.accurate_end (large_mesh q).1 run ctl hb.1 hb.2
    refine ⟨x, hx, ?_, C.endpoint_alternative run⟩
    rcases ha with ha | ha
    · rw [← face_abs q, face_add, face_large, abs_le] at ha
      linarith
    cases q <;> norm_num [sgn, large, Qval, Hval, face, abs_le] at ha ⊢ <;> linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease8 hexit hh
  rcases B.alternative8 hexit hh (!pos) with h | h
  · have hrec : R.TurnRecovers (large pos) ∨ R.TurnRecovers (large (!pos)) := by
      cases pos
      · exact (R.opposite_recovery (large_mesh true) (large_mesh false)
          (by norm_num [large, Qval]) (by norm_num [large, Qval])).symm
      · exact R.opposite_recovery (large_mesh true) (large_mesh false)
          (by norm_num [large, Qval]) (by norm_num [large, Qval])
    rcases hrec with recov | recov
    · exact ⟨pos, hl, recovered pos recov⟩
    exact ⟨!pos, h.1, recovered (!pos) recov⟩
  obtain ⟨s, y, hy, ho, hg⟩ := R.extra_tracked8 hh pos hl h.1 (B.ent_inc _ h.2.2).1
  obtain ⟨x, hx, hlo, ha⟩ := R.follow_large pos hl hy ho hg (by linarith [R.d_upper])
  exact ⟨pos, hl, x, by rw [zero_projection pos high hl]; exact hx, by linarith [C.f_lt], ha⟩

private theorem zero_long_of_source (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (high : 10 < tau R.row) (pos : Bool) (hl : R.row.size < R.excGap pos) {x : ℝ}
    (hx : C.Suffix (R.idx + 1) (R.x (large pos)) x) (hlo : -Qval - 8 ≤ face pos x)
    (ha : |large pos + x| < C.r ∨ C.Outer (large pos) x) :
    ∀ b : Bool, B.FoldPair R.row.size (-2) 2 (R.x (large pos) - R.row.step b) := by
  have projected := zero_projection pos (by linarith) hl
  have hsmall := (R.mem (small_mesh pos)).bounds
  have hlarge := (R.mem (large_mesh pos)).bounds
  have leg (b : Bool) : InStrip (R.x (large pos) - R.row.step b) := by
    rw [projected, InStrip, abs_le]
    unfold RowMark.excGap at hl
    unfold Row.size at hl
    cases pos <;> cases b <;>
      simp only [face, Bool.false_eq_true, ite_false, ite_true, Row.step_up, Row.step_down] at hl ⊢ <;>
      constructor <;> linarith [R.row.hu, R.row.hv]
  have cost (t : ℝ) (he : |t| ≤ 2) :
      C.FoldCost (R.idx + 1) t (R.x (large pos)) 16 := by
    apply C.fold_cost_plain hx
    have hx' := hx.2.bounds
    have z := abs_le.mp he
    rw [C.phi_eq_min, le_min_iff]
    rcases ha with ha | ha
    · rw [abs_lt] at ha
      cases pos
      · simp only [large, Bool.false_eq_true, ite_false] at ha
        rw [abs_of_pos (show 0 < t + x by linarith [C.r_lt])]
        constructor <;> linarith [C.f_lt, C.r_lt]
      simp only [large, ite_true] at ha
      rw [abs_of_neg (show t + x < 0 by linarith [C.r_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    unfold Outer at ha
    cases pos
    · simp only [face, large, Bool.false_eq_true, ite_false] at ha hlo
      rcases lt_abs.mp ha with h | h
      · exfalso; linarith [C.f_lt]
      rw [abs_of_neg (show t + x < 0 by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    simp only [face, large, ite_true] at ha hlo
    rcases lt_abs.mp ha with h | h
    · rw [abs_of_pos (show 0 < t + x by linarith [C.f_lt])]
      constructor <;> linarith [C.f_lt, C.r_lt]
    exfalso; linarith [C.f_lt]
  intro b
  have ht : Mesh (-2) := small_mesh false
  have hu : Mesh 2 := small_mesh true
  have a := cost (-2) (by norm_num)
  have c := cost 2 (by norm_num)
  exact B.equal_test (B.formal_far hexit ht b a (by linarith [hFormal_max R.row.size]))
    (B.formal_far hexit hu b c (by linarith [hFormal_max R.row.size]))
    (B.folded_post hexit ht b (leg b) a (by norm_num [edgeBudget]))
    (B.folded_post hexit hu b (leg b) c (by norm_num [edgeBudget]))

private theorem zero_long (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (_hd : k R.row ≤ 20) (high : 10 < tau R.row) :
    ∃ y : ℝ, (y = 43 ∨ y = -43) ∧ ∀ b : Bool, B.FoldPair R.row.size (-2) 2 (R.x y - R.row.step b) := by
  obtain ⟨pos, hl, x, hx, hlo, ha⟩ := B.zero_source hexit (by linarith)
  exact ⟨large pos, by cases pos <;> norm_num [large, Qval],
    B.zero_long_of_source hexit high pos hl hx hlo ha⟩

theorem turn_gap_zero (hexit : B.exitMark = .row R.idx R.hi R.marked) (hd : k R.row ≤ 20) :
    ∃ y : ℝ, (y = 43 ∨ y = -43) ∧
      (k R.row ≤ 15 ∨ C.A y ≤ 3.5 ∨
        (15 < tau R.row ∧ ∃ pos : Bool, y = large pos ∧ R.row.size < R.excGap pos ∧
          ∃ z x, C.Suffix (R.idx + 1) z x ∧ C.Outer (small (!pos)) x ∧
            |R.input (large pos) + R.row.step pos - z| ≤ R.row.size ∧ R.row.size < Nval - Qval)) ∧
      ∀ b : Bool, B.FoldPair R.row.size (-2) 2 (R.x y - R.row.step b) := by
  have ht : Mesh (-2) := by rw [show (-2 : ℝ) = small false by norm_num [small]]; exact small_mesh false
  have hu : Mesh 2 := by rw [show (2 : ℝ) = small true by norm_num [small]]; exact small_mesh true
  have hs : Mesh 43 := by rw [show (43 : ℝ) = Qval - 2 by norm_num [Qval]]; exact Half.right.mesh
  have hs' : Mesh (-43) := by rw [show (-43 : ℝ) = large false by norm_num [large, Qval]]; exact large_mesh false
  have heq : |(43 : ℝ) - (-2)| = Qval := by norm_num [Qval]
  have heq' : |(-43 : ℝ) - 2| = Qval := by norm_num [Qval]
  by_cases hneg : tau R.row < 0
  · by_cases hA : C.A 43 ≤ 3.5
    · refine ⟨43, .inl rfl, .inr (.inl hA), B.fold_ordinary_from hexit hd ht hu hs (.inr (by norm_num))
        heq (by norm_num) (.inr (by linarith)) (fun c hc => False.elim ((R.fold_nonneg hd hs c hc).not_gt hneg))⟩
    · have hAm : C.A (-43) ≤ 3.5 := by
        have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2 * C.f := C.total_deficit
        norm_num [A] at hA ⊢; linarith [C.f_lt]
      refine ⟨-43, .inr rfl, .inr (.inl hAm), fun b => B.fold_symm (B.fold_ordinary_from hexit hd hu ht hs'
        (.inr (by norm_num)) heq' (by norm_num) (.inr (by linarith))
        (fun c hc => False.elim ((R.fold_nonneg hd hs' c hc).not_gt hneg)) b)⟩
  rcases le_or_gt (tau R.row) 15 with h15 | h15
  · have hk15 : k R.row ≤ 15 := by rw [k, abs_of_nonneg (not_lt.mp hneg)]; exact h15
    rcases le_or_gt (tau R.row) 10 with hd' | hd'
    · by_cases hp : 4 ≤ |R.input 43|
      · exact ⟨43, .inl rfl, .inl hk15, B.fold_ordinary_from hexit hd ht hu hs (.inr (by norm_num)) heq (by norm_num) (.inr hd')
          (fun c hc => .inl ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
            by norm_num [edgeBudget], (R.zero_big hd hd' hs (by norm_num) hp c hc).to2⟩)⟩
      by_cases hm : 4 ≤ |R.input (-43)|
      · refine ⟨-43, .inr rfl, .inl hk15, fun b => B.fold_symm (B.fold_ordinary_from hexit hd hu ht hs'
          (.inr (by norm_num)) heq' (by norm_num) (.inr hd') ?_ b)⟩
        intro c hc
        left
        obtain ⟨y, hy, hb, ft, fu⟩ := R.zero_big hd hd' hs' (by norm_num) hm c hc
        exact ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
          by norm_num [edgeBudget], ⟨y, hy, hb, hb, fu, ft⟩⟩
      exact ⟨43, .inl rfl, .inl hk15, B.fold_ordinary_from hexit hd ht hu hs (.inr (by norm_num)) heq (by norm_num) (.inr hd')
        (fun b hx => .inl ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
          by norm_num [edgeBudget],
          (R.fold_zero hd hd' (R.fold_nonneg hd hs b hx) (by linarith) (by linarith)).to2⟩)⟩
    · obtain ⟨y, hy, hp⟩ := B.zero_long hexit hd hd'
      exact ⟨y, hy, .inl hk15, hp⟩
  · by_cases hf : C.f ≤ 1.75
    · obtain ⟨y, hy, hp⟩ := B.zero_long hexit hd (by linarith)
      exact ⟨y, hy, .inr (.inl (by linarith [(C.A_bounds y).2])), hp⟩
    · obtain ⟨pos, hl, z, x, hx, ho, hg, hsize⟩ := B.extra_strip_wide hexit (by linarith) (by linarith [C.f_add_r])
      obtain ⟨w, hw, hlo, ha⟩ := R.follow_large pos hl hx ho hg hsize
      refine ⟨large pos, by cases pos <;> norm_num [large, Qval],
        .inr (.inr ⟨h15, pos, rfl, hl, z, x, hx, ho, hg, hsize⟩),
        B.zero_long_of_source hexit (by linarith) pos hl
          (by rw [zero_projection pos (by linarith) hl]; exact hw) (by linarith [C.f_lt]) ha⟩

theorem turn_gap_ordinary (division : TrialDivision R) (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) {s s' t t' : ℝ} (ht : Mesh t) (hu : Mesh t')
    (hs : Mesh s) (hs' : Mesh s') (hint : ∃ n : ℤ, s = n) (hint' : ∃ n : ℤ, s' = n)
    (heq : |s - t| = Qval) (heq' : |s' - t'| = Qval)
    (he : (t + 1 ≤ t' ∧ t' ≤ t + 1) ∨ (t = -2 ∧ t' = 2)) :
    ∃ y, (y = s ∨ y = s') ∧ ∀ b : Bool, B.FoldPair R.row.size t t' (R.x y - R.row.step b) := by
  rcases he with he | ⟨rfl, rfl⟩
  · have d : |t' - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have d' : |t - t'| ≤ 1 := by rw [abs_sub_comm]; exact d
    have a := (fold_antipodes hs.1 ht.1 heq).1
    have a' := (fold_antipodes hs'.1 hu.1 heq').1
    have tm := abs_le.mp ht.1.2
    have tm' := abs_le.mp hu.1.2
    have sm := abs_le.mp hs.1.2
    have sm' := abs_le.mp hs'.1.2
    rcases ht.1.cases with h | h
    · have g : 3 ≤ t' := by linarith
      rw [abs_of_pos (by linarith : 0 < t)] at a
      have e : |s - t'| = Qval + 1 := by
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
        rw [abs_of_neg (by rcases heq with r | r <;> linarith : s - t' < 0)]
        rcases heq with r | r <;> linarith
      exact ⟨_, .inl rfl, B.fold_ordinary_pick division hexit hd ht hu hs hint heq d (by linarith) e⟩
    · have g : t' ≤ -2 := by rcases hu.1.cases with w | w <;> linarith
      rw [abs_of_neg (by linarith : t' < 0)] at a'
      have e : |s' - t| = Qval + 1 := by
        rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq'
        rw [abs_of_pos (by rcases heq' with r | r <;> linarith : 0 < s' - t)]
        rcases heq' with r | r <;> linarith
      exact ⟨_, .inr rfl, fun b => B.fold_symm (B.fold_ordinary_pick division hexit hd hu ht hs'
        hint' heq' d' (by linarith) e b)⟩
  have p : s = 43 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq
    rcases heq with e | e <;> linarith [abs_le.mp hs.1.2]
  have m : s' = -43 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at heq'
    rcases heq' with e | e <;> linarith [abs_le.mp hs'.1.2]
  subst s s'
  rcases le_or_gt (tau R.row) 10 with hd' | hd'
  case inr => exact B.zero_long hexit hd hd'
  by_cases hp : 4 ≤ |R.input 43|
  · exact ⟨_, .inl rfl, B.fold_ordinary_from hexit hd ht hu hs (.inr (by norm_num)) heq (by norm_num) (.inr hd')
      (fun c hc => .inl ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
        by norm_num [edgeBudget], (R.zero_big hd hd' hs (by norm_num) hp c hc).to2⟩)⟩
  by_cases hm : 4 ≤ |R.input (-43)|
  · refine ⟨_, .inr rfl, fun b => B.fold_symm (B.fold_ordinary_from hexit hd hu ht hs'
      (.inr (by norm_num)) heq' (by norm_num) (.inr hd') ?_ b)⟩
    intro c hc
    left
    obtain ⟨y, hy, hb, ft, fu⟩ := R.zero_big hd hd' hs' (by norm_num) hm c hc
    exact ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
      by norm_num [edgeBudget], ⟨y, hy, hb, hb, fu, ft⟩⟩
  exact ⟨_, .inl rfl, B.fold_ordinary_from hexit hd ht hu hs (.inr (by norm_num)) heq (by norm_num) (.inr hd')
    (fun b hx => .inl ⟨16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
      by norm_num [edgeBudget],
      (R.fold_zero hd hd' (R.fold_nonneg hd hs b hx) (by linarith) (by linarith)).to2⟩)⟩

theorem divide_all (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) : TrialDivision R := by
  intro s t u hs ht hu hint et eu _ hhi p
  have far : |s| + |u| = Qval + 1 := by
    rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at eu
    rcases hs.1.cases with h | h <;> rcases hu.1.cases with g | g
    · rcases eu with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
    · rw [abs_of_pos (by linarith : 0 < s), abs_of_neg (by linarith : u < 0)]
      rcases eu with e | e <;> linarith
    · rw [abs_of_neg (by linarith : s < 0), abs_of_pos (by linarith : 0 < u)]
      rcases eu with e | e <;> linarith
    rcases eu with e | e <;> linarith [abs_le.mp hs.1.2, abs_le.mp hu.1.2]
  have near := (fold_antipodes hs.1 ht.1 et).1
  have hs_split : |s| ≤ 7 ∨ (8 ≤ |s| ∧ |s| ≤ 38) ∨ 39 ≤ |s| := by
    obtain ⟨n, rfl⟩ := hint
    rcases (show |n| ≤ (7 : ℤ) ∨ (8 ≤ |n| ∧ |n| ≤ 38) ∨ 39 ≤ |n| by omega) with h | ⟨h1, h2⟩ | h
    · left; exact_mod_cast h
    · right; left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · right; right; exact_mod_cast h
  rcases hs_split with z | ⟨z8, z38⟩ | w
  · have h16 : 16 < tau R.row := by linarith [abs_nonneg (R.input s)]
    exact .inl ⟨15, by norm_num, B.low_pair hexit hs ht hu et eu z (by linarith [C.r_lt])
      (by linarith [B.exit_eighteen hexit])⟩
  · refine .inr ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    rcases le_or_gt (tau R.row - |R.input s|) (C.trialBudget - 4) with e | e
    · exact .inl e
    right
    have p' : |R.input s| < tau R.row - (C.trialBudget - 4) := by linarith
    have spec : ∃ pos, face pos s = |s| ∧ face pos t = |s| - 45 ∧ face pos u = |s| - 46 := by
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval)] at et
      rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval + 1)] at eu
      have mt := abs_le.mp ht.1.2
      have mu := abs_le.mp hu.1.2
      rcases hs.1.cases with h | h
      · refine ⟨false, ?_⟩
        simp only [face, Bool.false_eq_true, ite_false, abs_of_pos (show 0 < s by linarith)]
        rcases et with e | e <;> rcases eu with g | g <;> constructor <;> first
          | linarith
          | constructor <;> linarith
      refine ⟨true, ?_⟩
      simp only [face, ite_true, abs_of_neg (show s < 0 by linarith)]
      rcases et with e | e <;> rcases eu with g | g <;> constructor <;> first
        | linarith
        | constructor <;> linarith
    obtain ⟨pos, es, et', eu'⟩ := spec
    exact divide_labels R pos hd (B.exit_tuned hexit) (B.exit_twice hexit) hs ht hu hint
      ⟨by linarith, by linarith⟩ p' es et' eu'
  · exact .inl ⟨16, by norm_num, B.high_pair hexit hs (by linarith) (by linarith) w p⟩

private theorem fold_clip {x : ℝ} (hx : ¬ InStrip x) (hb : |x| ≤ Hval + 8) :
    ∃ y, InStrip y ∧ |y| = Hval ∧ |y - x| ≤ 8 := by
  have he : Hval < |x| := lt_of_not_ge hx
  rw [abs_le] at hb
  rcases lt_abs.mp he with h | h
  · exact ⟨Hval, by norm_num [InStrip, Hval], by norm_num [Hval],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨-Hval, by norm_num [InStrip, Hval], by norm_num [Hval],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem turn_gap_cut (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) :
    ∃ s : ℝ, (s = -2 ∨ s = 2) ∧ C.FoldCost (R.idx + 1) 43 (R.x s) (8 + C.f) ∧
      C.FoldCost (R.idx + 1) (-43) (R.x s) (8 + C.f) ∧
      (k R.row ≤ 15 ∨ (C.FoldCost (R.idx + 1) 43 (R.x s) 9 ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) 9) ∨
        C.A s ≤ 3.5 ∨
        (15 < tau R.row ∧ ∃ pos : Bool, s = small pos ∧ R.row.size < R.excGap pos ∧
          ∃ z y, C.Suffix (R.idx + 1) z y ∧ C.Outer (small (!pos)) y ∧
            |R.input (large pos) + R.row.step pos - z| ≤ R.row.size ∧ R.row.size < Nval - Qval)) ∧
      ∀ b : Bool, B.FoldPair R.row.size 43 (-43) (R.x s - R.row.step b) := by
  have ht : Mesh 43 := by
    rw [show (43 : ℝ) = Qval - 2 by norm_num [Qval]]
    exact Half.right.mesh
  have hu : Mesh (-43) := by
    rw [show (-43 : ℝ) = large false by norm_num [large, Qval]]
    exact large_mesh false
  have fp := C.f_lt
  have ec : C.edgeBudget 43 (-43) = 16 := by norm_num [edgeBudget]
  have ha : ∃ s, (s = -2 ∨ s = 2) ∧ C.FoldCost (R.idx + 1) 43 (R.x s) (8 + C.f) ∧
      C.FoldCost (R.idx + 1) (-43) (R.x s) (8 + C.f) ∧
      (k R.row ≤ 15 ∨ (C.FoldCost (R.idx + 1) 43 (R.x s) 9 ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) 9) ∨
        C.A s ≤ 3.5 ∨
        (15 < tau R.row ∧ ∃ pos : Bool, s = small pos ∧ R.row.size < R.excGap pos ∧
          ∃ z y, C.Suffix (R.idx + 1) z y ∧ C.Outer (small (!pos)) y ∧
            |R.input (large pos) + R.row.step pos - z| ≤ R.row.size ∧ R.row.size < Nval - Qval)) ∧
      ((∀ c, InStrip (R.x s - R.row.step c)) ∨
        ((∀ c, |R.x s - R.row.step c| ≤ Hval + 8) ∧
          ∃ P Q : ℝ, P ≤ 8 + C.f ∧ Q ≤ 8 + C.f ∧ P + Q ≤ 16 ∧
            C.FoldCost (R.idx + 1) 43 (R.x s) P ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) Q) ∨
        R.CutPair) := by
    obtain ⟨s, P, Q, e, hs, hP, hQ, hPQ, hqual, hp, hm⟩ := cut_tails R hd
    have hp8 : C.FoldCost (R.idx + 1) 43 (R.x s) (8 + C.f) := C.fold_cost_weaken hp hP
    have hm8 : C.FoldCost (R.idx + 1) (-43) (R.x s) (8 + C.f) := C.fold_cost_weaken hm hQ
    have hq_tail : (C.FoldCost (R.idx + 1) 43 (R.x s) 9 ∧ C.FoldCost (R.idx + 1) (-43) (R.x s) 9) ∨ C.A s ≤ 3.5 := by
      rcases hqual with ⟨hP9, hQ9⟩ | hA2
      · exact .inl ⟨C.fold_cost_weaken hp hP9, C.fold_cost_weaken hm hQ9⟩
      · exact .inr (by linarith)
    rcases le_or_gt (tau R.row) 8 with low | high
    · by_cases hc : ∀ c, |R.x s - R.row.step c| ≤ Hval + 8
      · exact ⟨_, e, hp8, hm8, .inr (hq_tail.imp_right Or.inl), .inr (.inl ⟨hc, P, Q, hP, hQ, hPQ, hp, hm⟩)⟩
      push Not at hc
      obtain ⟨c, ho⟩ := hc
      exact ⟨_, e, hp8, hm8, .inr (hq_tail.imp_right Or.inl),
        .inr (.inr (R.short_cut hd low hs (by rcases e with rfl | rfl <;> norm_num) c ho))⟩
    have hh : Hval + 8 < R.row.size := by unfold tau at high; linarith
    obtain ⟨pos, hl, _⟩ := B.exit_decrease8 hexit hh
    rcases B.alternative8 hexit hh (!pos) with h | h
    · refine ⟨_, e, hp8, hm8, .inr (hq_tail.imp_right Or.inl), .inl (fun c => ?_)⟩
      have m : s = small pos ∨ s = small (!pos) := by cases pos <;> simp [small] <;> tauto
      rcases m with rfl | rfl
      · exact (cut_inverse pos high hl).2 c
      exact (cut_inverse (!pos) high h.1).2 c
    obtain ⟨z, y, hy, ho, hg⟩ := R.extra_tracked8 hh pos hl h.1 (B.ent_inc _ h.2.2).1
    obtain ⟨a, b⟩ := long_cut pos high hl hy ho hg
    refine ⟨small pos, by cases pos <;> norm_num [small], a, b, ?_,
      .inl (fun c => (cut_inverse pos high hl).2 c)⟩
    rcases le_or_gt (tau R.row) 15 with h15 | h15
    · exact .inl (by rw [k, abs_of_pos (by linarith : 0 < tau R.row)]; exact h15)
    · exact .inr (.inr (.inr ⟨h15, pos, rfl, hl, z, y, hy, ho, hg, by linarith [R.d_upper]⟩))
  obtain ⟨s, e, hp, hm, hq, hc⟩ := ha
  refine ⟨s, e, hp, hm, hq, fun b => ?_⟩
  have ft := B.formal_far hexit ht b hp (by linarith [hFormal_max R.row.size])
  have fu := B.formal_far hexit hu b hm (by linarith [hFormal_max R.row.size])
  by_cases hx : InStrip (R.x s - R.row.step b)
  · exact B.equal_test ft fu (B.folded_post hexit ht b hx hp (by rw [sub_self, abs_zero, ec]; linarith))
      (B.folded_post hexit hu b hx hm (by rw [sub_self, abs_zero, ec]; linarith))
  rcases hc with h | ⟨h, P, Q, hP, hQ, hPQ, cP, cQ⟩ | ⟨y, P, Q, hy, hnear, cp, cq, pq, c₁, c₂⟩
  · exact (hx (h b)).elim
  · obtain ⟨y, hy, hyH, hclip⟩ := fold_clip hx (h b)
    exact B.folded_replace (P := P + 8) (Q := Q + 8) ht hu ft fu hx
      (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by rw [ec]; linarith)
      (by linarith) (by linarith) (B.folded_post hexit ht b hy cP (by linarith))
      (B.folded_post hexit hu b hy cQ (by linarith))
  exact B.folded_replace (P := P) (Q := Q) ht hu ft fu hx
    (by linarith [C.budget_ge]) (by linarith [C.budget_ge]) (by rw [ec]; linarith)
    (by linarith) (by linarith) (B.folded_pre hexit ht hy c₁) (B.folded_pre hexit hu hy c₂)

theorem bridge_spike_tests (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (htau : tau R.row ≤ 8)
    {s t₁ t₂ : ℝ} (hs : Mesh s) (ht₁ : Mesh t₁) (ht₂ : Mesh t₂)
    (hs43 : |s| = 43) (hd₁ : 41 ≤ |s - t₁| ∧ |s - t₁| ≤ 46) (hd₂ : 41 ≤ |s - t₂| ∧ |s - t₂| ≤ 46)
    (hdir₁ : 0 ≤ s * (s - t₁)) (hdir₂ : 0 ≤ s * (s - t₂)) (b : Bool) :
    hFormal R.row.size < |(B.trackPath t₁).z - (R.x s - R.row.step b)| ∧
    hFormal R.row.size < |(B.trackPath t₂).z - (R.x s - R.row.step b)| ∧
    ∃ y P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P + Q ≤ 38 ∧
      B.TurnGap t₁ y P ∧ B.TurnGap t₂ y Q ∧
      Turn.I (B.trackPath t₂).z (R.x s - R.row.step b) -
        Turn.I (B.trackPath t₁).z (R.x s - R.row.step b) =
      Turn.I (B.trackPath t₂).z y - Turn.I (B.trackPath t₁).z y := by
  have c_true (v : ℝ) (hv : Mesh v) (hdv : 41 ≤ |s - v| ∧ |s - v| ≤ 46) (hdirv : 0 ≤ s * (s - v)) :
      C.FoldCost (R.idx + 1) v (R.x s) 16 :=
    R.fold_true_price (P := 16) (by norm_num) hd hs hv
      ⟨10 + C.r, by linarith [C.r_pos], by linarith, by constructor <;> linarith [C.f_add_r]⟩ hdirv
  have ct₁ := c_true t₁ ht₁ hd₁ hdir₁
  have ct₂ := c_true t₂ ht₂ hd₂ hdir₂
  have ft₁ := B.formal_far hexit ht₁ b ct₁ (by linarith [hFormal_max R.row.size])
  have ft₂ := B.formal_far hexit ht₂ b ct₂ (by linarith [hFormal_max R.row.size])
  refine ⟨ft₁, ft₂, ?_⟩
  by_cases hx : InStrip (R.x s - R.row.step b)
  · exact ⟨R.x s - R.row.step b, 16, 16, by linarith [C.budget_ge], by linarith [C.budget_ge],
      by norm_num, B.folded_post hexit ht₁ b hx ct₁ (by simp),
      B.folded_post hexit ht₂ b hx ct₂ (by simp), rfl⟩
  · let c := decide (R.input s ≤ 0)
    have hp := (R.controlled hs).path
    have hp' := (fold_proj_geometry C R.row hd hp.2 b hx).1
    obtain ⟨hm, _, hdir⟩ := fold_trial R.row hd hp'
    have hdist : |R.input s + R.row.step c - foldOut R.row c| ≤ 8 := by
      change |R.input s| ≤ R.row.u + R.row.v - Hval at hp'
      change R.row.u + R.row.v - Hval ≤ 8 at htau
      rw [abs_le] at hp' ⊢
      unfold c
      by_cases h : R.input s ≤ 0
      · simp only [decide_eq_true h, foldOut, foldEdge, ite_true, Bool.not_true, Row.step_down, Row.step_up]
        constructor <;> linarith
      · simp only [decide_eq_false h, foldOut, foldEdge, Bool.false_eq_true, ite_false, Bool.not_false,
          Row.step_down, Row.step_up]
        constructor <;> linarith
    have hown : |C.own s R.idx| ≤ Hval := (C.own s).mem _ R.hi.le
    have hgap : C.gap R.idx s (R.input s) ≤ Hval + 8 :=
      (abs_sub _ _).trans (by linarith)
    have hsz : |(C.body[R.idx]'R.hi).size - Hval| ≤ 20 := hd
    have htau' : (C.body[R.idx]'R.hi).size - Hval ≤ 8 := htau
    have hdist' : |R.input s + (C.body[R.idx]'R.hi).step c - (foldEdge c + (C.body[R.idx]'R.hi).step (!c))| ≤ 8 := hdist
    have c_out (v : ℝ) (hv : Mesh v) (hdv : 41 ≤ |s - v| ∧ |s - v| ≤ 46) (hdirv : 0 ≤ s * (s - v)) :
        C.FoldCost R.idx v (foldEdge c) 19 := by
      apply C.fold_cost_prepend R.hi (fold_edge_mem c).1 (!c)
      exact C.fold_signed (M := 13) (P := 19) (by norm_num) (by norm_num) R.hi hs.1 hp c hm
        ⟨(abs_le.mp hsz).1, by linarith [(abs_le.mp hsz).2]⟩
        (by linarith [C.r_lt])
        (hdist'.trans (by norm_num)) (by linarith) hdir
        (by linarith [C.A_bounds s, C.f_lt]) (.inl (by linarith)) hv.1 hdirv
        ⟨by linarith [C.f_lt], by linarith⟩
    have gt₁ := B.folded_pre hexit ht₁ (fold_edge_mem c).1 (c_out t₁ ht₁ hd₁ hdir₁)
    have gt₂ := B.folded_pre hexit ht₂ (fold_edge_mem c).1 (c_out t₂ ht₂ hd₂ hdir₂)
    refine ⟨foldEdge c, 19, 19, by linarith [C.budget_ge], by linarith [C.budget_ge], by norm_num,
      gt₁, gt₂, ?_⟩
    have hx' : Hval - 25 ≤ |R.x s - R.row.step b| := by unfold InStrip at hx; linarith
    have ha : Hval - (Hval - |foldEdge c|) ≤ |foldEdge c| := by linarith
    rw [fold_const (B.fold_z_mem ht₂) (B.fold_z_mem ht₁) hx' (by linarith [hFormal_min R.row.size])
          (by linarith [hFormal_min R.row.size]),
        fold_const (B.fold_z_mem ht₂) (B.fold_z_mem ht₁) ha
          (by linarith [(fold_edge_mem c).2, B.fold_terminal gt₂])
          (by linarith [(fold_edge_mem c).2, B.fold_terminal gt₁])]

theorem bridge_spike_tests_neg (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hneg : tau R.row < 0)
    {s t₁ t₂ : ℝ} (hs : Mesh s) (ht₁ : Mesh t₁) (ht₂ : Mesh t₂)
    (hd₁ : 40 ≤ |s - t₁| ∧ |s - t₁| ≤ 46) (hd₂ : 40 ≤ |s - t₂| ∧ |s - t₂| ≤ 46)
    (hdir₁ : 0 ≤ s * (s - t₁)) (hdir₂ : 0 ≤ s * (s - t₂)) (b : Bool) :
    hFormal R.row.size < |(B.trackPath t₁).z - (R.x s - R.row.step b)| ∧
    hFormal R.row.size < |(B.trackPath t₂).z - (R.x s - R.row.step b)| ∧
    ∃ y P Q : ℝ, P ≤ C.trialBudget ∧ Q ≤ C.trialBudget ∧ P + Q ≤ 38 ∧
      B.TurnGap t₁ y P ∧ B.TurnGap t₂ y Q ∧
      Turn.I (B.trackPath t₂).z (R.x s - R.row.step b) -
        Turn.I (B.trackPath t₁).z (R.x s - R.row.step b) =
      Turn.I (B.trackPath t₂).z y - Turn.I (B.trackPath t₁).z y := by
  have c_true (v : ℝ) (hv : Mesh v) (hdv : 40 ≤ |s - v| ∧ |s - v| ≤ 46) (hdirv : 0 ≤ s * (s - v)) :
      C.FoldCost (R.idx + 1) v (R.x s) 17 :=
    R.fold_true_price (P := 17) (by norm_num) hd hs hv
      ⟨10, le_rfl, by linarith [C.r_lt], by constructor <;> linarith [C.f_lt]⟩ hdirv
  have ct₁ := c_true t₁ ht₁ hd₁ hdir₁
  have ct₂ := c_true t₂ ht₂ hd₂ hdir₂
  have hx : InStrip (R.x s - R.row.step b) := by
    by_contra hno
    exact (R.fold_nonneg hd hs b hno).not_gt hneg
  exact ⟨B.formal_far hexit ht₁ b ct₁ (by linarith [hFormal_max R.row.size]),
    B.formal_far hexit ht₂ b ct₂ (by linarith [hFormal_max R.row.size]),
    R.x s - R.row.step b, 17, 17, by linarith [C.budget_ge], by linarith [C.budget_ge],
    by norm_num, B.folded_post hexit ht₁ b hx ct₁ (by simp),
    B.folded_post hexit ht₂ b hx ct₂ (by simp), rfl⟩

end BlockContext
end C95.TwoRefContext
