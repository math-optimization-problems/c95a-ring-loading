module

public import C95.TurnCompare
public import C95.TurnExitSteps
public import C95.TurnInputs
public import C95.Sec5_OddCycles
public import C95.TurnRecover
public import C95.TurnLevels

@[expose] public section
noncomputable section


namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

def SafeMesh (s : ℝ) : Prop :=
  (0 < s → RowMark.SafeHalf s) ∧ (s < 0 → RowMark.SafeHalf (s + Qval))

private theorem safeMesh_lab (i : ℤ) : SafeMesh (lab i) :=
  ⟨RowMark.safeHalf_lab_pos i, RowMark.safeHalf_lab_neg i⟩

private theorem safeMesh_middle {v : ℝ} (h : 7 ≤ |v| ∧ |v| ≤ 38) : SafeMesh v := by
  refine ⟨fun hp => .inr (.inr ?_), fun hn => .inr (.inr ?_)⟩
  · rw [abs_of_pos hp] at h; unfold Qval; constructor <;> linarith
  · rw [abs_of_neg hn] at h; unfold Qval; constructor <;> linarith

private theorem star_cross (R : C.RowMark) (hp : R.markSign = 1)
    {s t : ℝ} (hs : Half s) (ht : Half t) (hs' : RowMark.SafeHalf s) (ht' : RowMark.SafeHalf t) (g : s ≤ t+2) :
    R.F s - R.G t < W R.row / 2 ∧ R.G s - R.F t < W R.row / 2 := by
  rcases le_or_gt s t with h|h
  · exact R.mixed_forward hp hs ht hs' ht' h
  have a := R.nearby (.full hs) (.full ht) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have b := R.nearby (.full ht) (.full hs) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at a
  rw [abs_of_nonpos (by linarith : t-s ≤ 0),abs_le] at b
  norm_num [liftErr,loss,W] at a b ⊢
  constructor <;> linarith

private theorem star_period {s t : ℝ} {p q : ℤ} (hs : Mesh s) (ht : Mesh t)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 90) :
    q=p ∨ q=p+1 := by
  have a := abs_le.mp hs.1.2
  have b := abs_le.mp ht.1.2
  have low : (p:ℝ) - 1 < q := by linarith
  have high : (q:ℝ) < p + 2 := by linarith
  have low' : p-1 < q := by exact_mod_cast low
  have high' : q < p+2 := by exact_mod_cast high
  omega

private theorem star_rise (R : C.RowMark) (hp : R.markSign = 1)
    {s t : ℝ} {p q : ℤ} (hs : Mesh s) (ht : Mesh t) (hs' : SafeMesh s) (ht' : SafeMesh t)
    (h40 : 0 < s * t → |s - t| ≤ 40)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 90) :
    R.V s + (p:ℝ)*W R.row < R.V t + (q:ℝ)*W R.row := by
  have a := abs_le.mp hs.1.2
  have b := abs_le.mp ht.1.2
  rcases star_period hs ht lo hi with eq|eq
  · rw [eq] at lo ⊢
    have hsn : s < 0 := by rcases hs.1.cases with h|h <;> linarith
    have htp : 0 < t := by rcases ht.1.cases with h|h <;> linarith
    have hs'' := Half.of_neg hs hsn
    have ht'' := Half.of_pos ht htp
    have e := R.V_neg hs''
    rw [add_sub_cancel_right] at e
    rw [e,R.V_pos ht'',hp,one_mul]
    linarith [(star_cross R hp hs'' ht'' (hs'.2 hsn) (ht'.1 htp) (by linarith)).2]
  rw [eq, Int.cast_add, Int.cast_one,add_mul,one_mul] at lo hi ⊢
  rcases hs.1.cases with h|h
  · have hsp : 0 < s := by linarith
    have hs'' := Half.of_pos hs hsp
    rw [R.V_pos hs'']
    rcases ht.1.cases with v|v
    · have ht'' := Half.of_pos ht (by linarith)
      rw [R.V_pos ht'']
      have u := R.F_bound (.full hs'') (.full ht'') (.inl (h40 (mul_pos hs''.pos ht''.pos)))
      rw [abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at u
      norm_num [liftErr,loss] at u
      unfold W
      linarith
    have htn : t < 0 := by linarith
    have ht'' := Half.of_neg ht htn
    have e := R.V_neg ht''
    rw [add_sub_cancel_right] at e
    rw [e,hp,one_mul]
    linarith [(star_cross R hp hs'' ht'' (hs'.1 hsp) (ht'.2 htn) (by linarith)).1]
  have hs'' := Half.of_neg hs (by linarith)
  have ht'' := Half.of_neg ht (by linarith)
  have e := R.V_neg hs''
  have f := R.V_neg ht''
  rw [add_sub_cancel_right] at e f
  rw [e,f]
  have hst : 0 < s * t := mul_pos_of_neg_of_neg (by linarith) (by linarith [ht''.1])
  have u := R.G_bound (.full hs'') (.full ht'')
    (.inl (by rw [add_sub_add_right_eq_sub]; exact h40 hst))
  rw [add_sub_add_right_eq_sub,abs_of_nonneg (by linarith : 0 ≤ s-t),abs_le] at u
  norm_num [liftErr,loss] at u
  unfold W
  linarith

theorem sheet_interval {s t : ℝ} {p q i j : ℤ}
    (hs : Mesh s) (ht : Mesh t) (hs' : SafeMesh s) (ht' : SafeMesh t)
    (h40 : 0 < s * t → |s - t| ≤ 40)
    (lo : 44 ≤ (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval))
    (hi : (t+(q:ℝ)*Hval)-(s+(p:ℝ)*Hval) ≤ 90)
    (first : B.entMark.liftAt s+(p:ℝ)*B.entMark.width-B.entMark.projection s=(i:ℝ)*B.entMark.width)
    (last : B.entMark.liftAt t+(q:ℝ)*B.entMark.width-B.entMark.projection t=(j:ℝ)*B.entMark.width) :
    i ≤ j := by
  have rise : B.entMark.liftAt s+(p:ℝ)*B.entMark.width <
      B.entMark.liftAt t+(q:ℝ)*B.entMark.width := by
    rcases B.entrance with e|⟨a,ha,hm,e⟩
    · rw [e]
      simp only [Mark.liftAt,Mark.width]
      linarith
    have h := B.ent_pos
    rw [e] at h ⊢
    exact star_rise (RowMark.mk (C:=C) a ha hm) h hs ht hs' ht' h40 lo hi
  by_contra! h
  have g : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
  have step := mul_le_mul_of_nonneg_right g B.width_pos.le
  rw [add_mul,one_mul] at step
  linarith [(abs_le.mp (B.entrance_distance ht hs)).2]

end C95.TwoRefContext.BlockContext

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

def LevelInside (i : ℤ) : Prop :=
  Middle (lab i) (lab (i+1)) →
  ∀ v : ℝ, Mesh v → lab i ≤ v → v ≤ lab (i+1) → lab (i+1)-lab i ≤ 2 →
    B.entMark.liftAt v+(period i:ℝ)*B.entMark.width-B.entMark.projection v=
      (B.sheet i:ℝ)*B.entMark.width

private def realLevel (i : ℤ) (v : ℝ) : ℤ :=
  Classical.choose (B.entrance_mod v) + period i

private theorem realLevel_spec (i : ℤ) (v : ℝ) :
    B.entMark.liftAt v+(period i:ℝ)*B.entMark.width-B.entMark.projection v =
      (B.realLevel i v : ℝ)*B.entMark.width := by
  have h := Classical.choose_spec (B.entrance_mod v)
  rw [realLevel,Int.cast_add,add_mul,← h]
  ring

private theorem level_main (i : ℤ) : B.realLevel i (lab i) = B.sheet i := by
  have a := B.realLevel_spec i (lab i)
  have b := B.sheet_eq i
  unfold X liftX at b
  have e : (B.realLevel i (lab i) : ℝ) = (B.sheet i : ℝ) := by
    apply mul_right_cancel₀ B.width_pos.ne'
    exact a.symm.trans b
  exact_mod_cast e

private theorem level_period (i : ℤ) (v : ℝ) :
    B.realLevel (i+84) v = B.realLevel i v + 1 := by
  rw [realLevel,realLevel,period_succ,add_assoc]

private theorem level_interval {i j : ℤ} {v w : ℝ} (hv : Mesh v) (hw : Mesh w)
    (hv' : SafeMesh v) (hw' : SafeMesh w)
    (h40 : 0 < v * w → |v - w| ≤ 40)
    (lo : 44 ≤ loc j - loc i + (w-lab j) - (v-lab i))
    (hi : loc j - loc i + (w-lab j) - (v-lab i) ≤ 90) :
    B.realLevel i v ≤ B.realLevel j w := by
  exact B.sheet_interval hv hw hv' hw' h40
    (by linarith only [lo,lab_unroll i,lab_unroll j])
    (by linarith only [hi,lab_unroll i,lab_unroll j])
    (B.realLevel_spec i v) (B.realLevel_spec j w)

private theorem ordered_loc {i j : ℤ} (e : i ≤ j) : loc i ≤ loc j := by
  rcases e.eq_or_lt with h|h
  · exact le_of_eq (congrArg loc h)
  exact (loc_strict h).le

private theorem full_loc (i : ℤ) : loc (i+84) = loc i + 90 := by
  rw [show i+84=i+42+42 by omega,loc_anti,loc_anti]
  ring

private theorem middle_step {i : ℤ} (hm : Middle (lab i) (lab (i+1))) :
    i % 84 ≠ 83 ∧ lab (i+1) = lab i + 1 := by
  have hcut : i % 84 ≠ 83 := by
    intro hc
    have h1 := (lab_cut hc).1
    unfold Middle at hm
    rw [h1] at hm
    norm_num at hm
  refine ⟨hcut, ?_⟩
  rcases lab_space hcut with ⟨a, b⟩ | ⟨a, _⟩
  · linarith
  · unfold Middle at hm; rw [a] at hm; norm_num at hm

private theorem middle_in {i : ℤ} {v : ℝ} (hm : Middle (lab i) (lab (i+1)))
    (a : lab i ≤ v) (b : v ≤ lab (i+1)) : 7 ≤ |v| ∧ |v| ≤ 38 := by
  have hst := (middle_step hm).2
  unfold Middle at hm
  rcases le_abs.mp hm.1 with h | h
  · rw [abs_of_pos (by linarith : 0 < v)]
    exact ⟨by linarith, by linarith [le_abs_self (lab (i+1))]⟩
  · rw [abs_of_neg (by linarith : v < 0)]
    exact ⟨by linarith [neg_le_abs (lab (i+1)), abs_of_neg (by linarith : lab (i+1) < 0)],
      by linarith [neg_le_abs (lab i)]⟩

private theorem h40_of_middle {x y : ℝ} (hx : Mesh x) (hy : Mesh y)
    (hm : (7 ≤ |x| ∧ |x| ≤ 38) ∨ (7 ≤ |y| ∧ |y| ≤ 38)) :
    0 < x * y → |x - y| ≤ 40 := by
  intro hpos
  have bx := hx.1.2
  have by' := hy.1.2
  rcases mul_pos_iff.mp hpos with ⟨px, py⟩ | ⟨nx, ny⟩
  · rw [abs_of_pos px] at bx hm
    rw [abs_of_pos py] at by' hm
    rw [abs_le]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1.1, hy.1.1,
      abs_of_pos px, abs_of_pos py]
  · rw [abs_of_neg nx] at bx hm
    rw [abs_of_neg ny] at by' hm
    rw [abs_le]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1.1, hy.1.1,
      abs_of_neg nx, abs_of_neg ny]

private def edgeHigh (i : ℤ) : Prop :=
  B.sheet 0 < B.sheet i ∨
  (Middle (lab i) (lab (i+1)) ∧
    ∃ v : ℝ, Mesh v ∧ lab i ≤ v ∧ v ≤ lab (i+1) ∧ B.sheet 0 < B.realLevel i v)

private theorem first_high (hmono : ∀ a b : ℤ, a + 41 ≤ b → B.sheet a ≤ B.sheet b) :
    ∃ q : ℤ, B.edgeHigh q ∧ ∀ j : ℤ, j < q →
        B.sheet j ≤ B.sheet 0 ∧
        (Middle (lab j) (lab (j+1)) → ∀ v : ℝ, Mesh v →
          lab j ≤ v → v ≤ lab (j+1) → B.realLevel j v ≤ B.sheet 0) := by
  classical
  have start : ∃ n : ℕ, B.edgeHigh ((n:ℤ)-125) := by
    refine ⟨209, .inl ?_⟩
    rw [show ((209:ℕ):ℤ)-125=0+84 by omega, B.sheet_period]
    omega
  let q := (Nat.find start : ℤ)-125
  refine ⟨q, Nat.find_spec start, ?_⟩
  intro j hj
  by_cases old : j < -125
  · refine ⟨hmono j 0 (by omega), fun hmid v hv a b => ?_⟩
    have hst := (middle_step hmid).2
    have h := B.level_interval (i:=j) (j:=j+84) hv (lab_mesh (j+84))
      (safeMesh_middle (middle_in hmid a b)) (safeMesh_lab (j+84))
      (fun _ => by rw [lab_period, abs_le]; constructor <;> linarith)
      (by rw [full_loc, lab_period]; linarith)
      (by rw [full_loc, lab_period]; linarith)
    rw [B.level_main] at h
    exact h.trans (hmono (j+84) 0 (by omega))
  have small : (j+125).toNat < Nat.find start := by unfold q at hj; omega
  have before := Nat.find_min start small
  rw [show ((j+125).toNat : ℤ)-125=j by omega] at before
  exact ⟨le_of_not_gt (fun e => before (.inl e)),
    fun hmid v hv a b => le_of_not_gt (fun e => before (.inr ⟨hmid, v, hv, a, b, e⟩))⟩

theorem clean_real_of_mono (hmono : ∀ a b : ℤ, a + 41 ≤ b → B.sheet a ≤ B.sheet b) :
    ∃ i : ℤ, (∀ j, i ≤ j → j < i+42 → B.sheet (j+1)=B.sheet j) ∧
              (∀ j, i ≤ j → j < i+42 → B.LevelInside j) := by
  obtain ⟨q, hq, before⟩ := B.first_high hmono
  have upper_v (j : ℤ) (hj : j < q+84) : B.sheet j ≤ B.sheet 0 + 1 := by
    have h := (before (j-84) (by omega)).1
    have t := B.sheet_period (j-84)
    rw [sub_add_cancel] at t
    omega
  have upper_in (j : ℤ) (hj : j < q+84) (hmid : Middle (lab j) (lab (j+1)))
      (v : ℝ) (hv : Mesh v) (lo : lab j ≤ v) (hi : v ≤ lab (j+1)) :
      B.realLevel j v ≤ B.sheet 0 + 1 := by
    have e1 : lab (j-84) = lab j := by simpa only [sub_add_cancel] using (lab_period (j-84)).symm
    have e2 : lab (j-84+1) = lab (j+1) := by
      rw [show j-84+1 = j+1-84 by omega]
      simpa only [sub_add_cancel] using (lab_period (j+1-84)).symm
    have g := (before (j-84) (by omega)).2 (by rw [e1, e2]; exact hmid) v hv
      (by rw [e1]; exact lo) (by rw [e2]; exact hi)
    have t := B.level_period (j-84) v
    rw [sub_add_cancel] at t
    omega
  by_cases hqv : B.sheet 0 < B.sheet q
  · have major (j : ℤ) (jl : q+41 ≤ j) (ju : j ≤ q+83) : B.sheet j = B.sheet 0 + 1 := by
      have top := upper_v j (by omega)
      have bot := hqv.trans_le (hmono q j (by omega))
      omega
    refine ⟨q+41, fun j jl ju => ?_, fun j jl ju hmid v hv lo hi _ => ?_⟩
    · rw [major (j+1) (by omega) (by omega), major j jl (by omega)]
    · have ⟨hcut, hst⟩ := middle_step hmid
      have hvin := middle_in hmid lo hi
      have next := lab_unroll (j+1)
      rw [period_next hcut] at next
      have top := upper_in j (by omega) hmid v hv lo hi
      have end_le := ordered_loc (show j+1 ≤ q+84 by omega)
      rw [full_loc] at end_le
      have enough : 44 ≤ loc j - loc q + (v - lab j) - (lab q - lab q) := by
        have shift := ordered_loc (show q+42 ≤ j+1 by omega)
        rw [loc_anti] at shift
        linarith [lab_unroll j]
      have bot := B.level_interval (i:=q) (j:=j) (lab_mesh q) hv
        (safeMesh_lab q) (safeMesh_middle hvin)
        (h40_of_middle (lab_mesh q) hv (.inr hvin)) enough (by linarith [lab_unroll j])
      rw [B.level_main] at bot
      have eq : B.realLevel j v = B.sheet 0 + 1 := by omega
      rw [B.realLevel_spec, eq, major j jl (by omega)]
  · have hqle : B.sheet q ≤ B.sheet 0 := le_of_not_gt hqv
    obtain ⟨hmid_q, p, hp, ha, hb, high⟩ := hq.resolve_left hqv
    have hqst := (middle_step hmid_q).2
    have hpin := middle_in hmid_q ha hb
    have major (j : ℤ) (jl : q+42 ≤ j) (ju : j ≤ q+84) : B.sheet j = B.sheet 0 + 1 := by
      have top : B.sheet j ≤ B.sheet 0 + 1 := by
        rcases lt_or_ge j (q+84) with l | l
        · exact upper_v j l
        · have hj : j = q+84 := by omega
          rw [hj, B.sheet_period]; omega
      have l := ordered_loc jl
      have h := ordered_loc ju
      rw [loc_anti] at l
      rw [full_loc] at h
      have z := B.level_interval (i:=q) (j:=j) hp (lab_mesh j)
        (safeMesh_middle hpin) (safeMesh_lab j)
        (h40_of_middle hp (lab_mesh j) (.inl hpin))
        (by linarith) (by linarith)
      rw [B.level_main] at z
      omega
    refine ⟨q+42, fun j jl ju => ?_, fun j jl ju hmid v hv lo hi _ => ?_⟩
    · rw [major (j+1) (by omega) (by omega), major j jl (by omega)]
    · have ⟨hcut, hst⟩ := middle_step hmid
      have hvin := middle_in hmid lo hi
      have next := lab_unroll (j+1)
      rw [period_next hcut] at next
      have top := upper_in j (by omega) hmid v hv lo hi
      have end_le := ordered_loc (show j+1 ≤ q+84 by omega)
      rw [full_loc] at end_le
      have shift := ordered_loc jl
      rw [loc_anti] at shift
      have bot := high.trans_le (B.level_interval (i:=q) (j:=j) hp hv
        (safeMesh_middle hpin) (safeMesh_middle hvin)
        (h40_of_middle hp hv (.inl hpin)) (by linarith) (by linarith [lab_unroll j]))
      have eq : B.realLevel j v = B.sheet 0 + 1 := by omega
      rw [B.realLevel_spec, eq, major j jl (by omega)]

private theorem spike_level_inside (S : B.SheetSpike) {m : ℤ}
    (hm1 : S.start ≤ m) (hm2 : m < S.start + 42) : B.LevelInside m := by
  intro hmid v hv lo hi _
  have ⟨hcut, hst⟩ := middle_step hmid
  have hvin := middle_in hmid lo hi
  have hne : m ≠ S.mid := by
    rintro rfl
    have hi0 := S.hi₀
    have hmi := S.hmid
    cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hi0 hmi
    · have hlab : lab S.mid = -2 := by rw [hmi]; norm_num [lab, g, hi0]
      unfold Middle at hmid; rw [hlab] at hmid; norm_num at hmid
    · have hmod : S.mid % 84 = 42 := by omega
      have hlab : lab S.mid = 2 := by norm_num [lab, g, hmod]
      unfold Middle at hmid; rw [hlab] at hmid; norm_num at hmid
  have hsh : B.sheet m = S.level := S.sheet_flat m hm1 (by omega) hne
  have next := lab_unroll (m+1)
  rw [period_next hcut] at next
  have hloc1 : loc (m+1) = loc m + 1 := by linarith [lab_unroll m]
  have hmid_int : 7 ≤ |g (m % 84)| ∧ |g (m % 84)| ≤ 38 ∧
      7 ≤ |g ((m + 1) % 84)| ∧ |g ((m + 1) % 84)| ≤ 38 := by
    unfold Middle lab at hmid
    exact_mod_cast hmid
  have hi0 := S.hi₀
  have hst0 := S.hstart
  have hlv := S.hlevel
  have hsi0 := S.sheet_i₀
  have hdip := S.sheet_dip
  cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hi0 hst0 hlv
  · have hm_range : S.i₀ - 36 ≤ m ∧ m ≤ S.i₀ - 6 := by
      have hlt : S.i₀ - 40 ≤ m ∧ m ≤ S.i₀ + 1 := by omega
      have hne42 : m ≠ S.i₀ + 1 := by
        rintro rfl
        have hm42 : (S.i₀ + 1) % 84 = 42 := by omega
        rw [hm42] at hmid_int; norm_num [g] at hmid_int
      have hne41 : m ≠ S.i₀ := by
        rintro rfl
        rw [hi0] at hmid_int; norm_num [g] at hmid_int
      have hm_lt41 : 1 ≤ m % 84 ∧ m % 84 ≤ 40 := by omega
      have hmp1 : (m + 1) % 84 = m % 84 + 1 := by omega
      rw [hmp1] at hmid_int
      unfold g at hmid_int
      have hd1 : m % 84 / 42 = 0 := by omega
      have hd2 : (m % 84 + 1) / 42 = 0 := by omega
      rw [hd1, hd2, abs_of_neg (by omega), abs_of_neg (by omega)] at hmid_int
      omega
    have hbot_sh : B.sheet (S.i₀ - 84) = S.level := by
      have hp := B.sheet_period (S.i₀ - 84)
      rw [sub_add_cancel] at hp
      omega
    have htop_sh : B.sheet (S.i₀ + 43) = S.level := by omega
    have l1 := ordered_loc (show S.i₀ - 84 + 42 ≤ m by omega)
    rw [loc_anti] at l1
    have u1 := ordered_loc (show m + 1 ≤ S.i₀ - 84 + 84 by omega)
    rw [full_loc] at u1
    have hbot := B.level_interval (i := S.i₀ - 84) (j := m) (lab_mesh (S.i₀ - 84)) hv
      (safeMesh_lab (S.i₀ - 84)) (safeMesh_middle hvin)
      (h40_of_middle (lab_mesh (S.i₀ - 84)) hv (.inr hvin)) (by linarith) (by linarith)
    rw [B.level_main, hbot_sh] at hbot
    have l2 := ordered_loc (show m + 1 + 42 ≤ S.i₀ + 43 by omega)
    rw [loc_anti] at l2
    have u2 := ordered_loc (show S.i₀ + 43 ≤ m + 84 by omega)
    rw [full_loc] at u2
    have htop := B.level_interval (i := m) (j := S.i₀ + 43) hv (lab_mesh (S.i₀ + 43))
      (safeMesh_middle hvin) (safeMesh_lab (S.i₀ + 43))
      (h40_of_middle hv (lab_mesh (S.i₀ + 43)) (.inl hvin)) (by linarith) (by linarith)
    rw [B.level_main, htop_sh] at htop
    have eq : B.realLevel m v = S.level := by omega
    rw [B.realLevel_spec, eq, hsh]
  · have hm_range : S.i₀ + 48 ≤ m ∧ m ≤ S.i₀ + 78 := by
      have hlt : S.i₀ + 41 ≤ m ∧ m ≤ S.i₀ + 82 := by omega
      have hne40 : m ≠ S.i₀ + 41 := by
        rintro rfl
        have hm40 : (S.i₀ + 41) % 84 = 40 := by omega
        rw [hm40] at hmid_int; norm_num [g] at hmid_int
      have hne41 : m ≠ S.i₀ + 42 := by
        rintro rfl
        have hm41 : (S.i₀ + 42) % 84 = 41 := by omega
        rw [hm41] at hmid_int; norm_num [g] at hmid_int
      have hm_ge42 : 42 ≤ m % 84 ∧ m % 84 ≤ 81 := by omega
      have hmp1 : (m + 1) % 84 = m % 84 + 1 := by omega
      rw [hmp1] at hmid_int
      unfold g at hmid_int
      have hd1 : m % 84 / 42 = 1 := by omega
      have hd2 : (m % 84 + 1) / 42 = 1 := by omega
      rw [hd1, hd2, abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at hmid_int
      omega
    have hbot_sh : B.sheet S.i₀ = S.level := by omega
    have htop_sh : B.sheet (S.i₀ + 127) = S.level := by
      have hp := B.sheet_period (S.i₀ + 43)
      rw [show S.i₀ + 43 + 84 = S.i₀ + 127 by omega] at hp
      omega
    have l1 := ordered_loc (show S.i₀ + 42 ≤ m by omega)
    rw [loc_anti] at l1
    have u1 := ordered_loc (show m + 1 ≤ S.i₀ + 84 by omega)
    rw [full_loc] at u1
    have hbot := B.level_interval (i := S.i₀) (j := m) (lab_mesh S.i₀) hv
      (safeMesh_lab S.i₀) (safeMesh_middle hvin)
      (h40_of_middle (lab_mesh S.i₀) hv (.inr hvin)) (by linarith) (by linarith)
    rw [B.level_main, hbot_sh] at hbot
    have l2 := ordered_loc (show m + 1 + 42 ≤ S.i₀ + 127 by omega)
    rw [loc_anti] at l2
    have u2 := ordered_loc (show S.i₀ + 127 ≤ m + 84 by omega)
    rw [full_loc] at u2
    have htop := B.level_interval (i := m) (j := S.i₀ + 127) hv (lab_mesh (S.i₀ + 127))
      (safeMesh_middle hvin) (safeMesh_lab (S.i₀ + 127))
      (h40_of_middle hv (lab_mesh (S.i₀ + 127)) (.inl hvin)) (by linarith) (by linarith)
    rw [B.level_main, htop_sh] at htop
    have eq : B.realLevel m v = S.level := by omega
    rw [B.realLevel_spec, eq, hsh]

end C95.TwoRefContext.BlockContext

namespace C95.TwoRefContext
open Turn
variable {C : TwoRefContext}
namespace RowMark
variable (R : C.RowMark)

def leftLimit := projLo R.row + R.row.u
def firstTest (i : ℤ) := R.x (lab (i+42)) + R.row.u
def liftedTest (i : ℤ) := R.phase (i+42) + R.row.u

theorem test_bounds (hd : k R.row ≤ 20) :
    Bounds (k R.row) R.row.size R.leftLimit := by
  have cap : R.row.size ≤ Hval+k R.row := by unfold k tau;linarith [le_abs_self (R.row.size-Hval)]
  refine ⟨⟨R.k_nonneg, hd⟩, hd, ?_⟩
  unfold leftLimit projLo
  split
  · rename_i h
    rw [sub_add_cancel, k, abs_of_nonneg h]
    have e := (p0_abs R.row).trans (max_le le_rfl h)
    exact ⟨e, (le_abs_self _).trans e,
      by simpa only [k, abs_of_nonneg h] using (show 7 + k R.row ≤ hFormal R.row.size from hFormal_step hd),
      by unfold tau; linarith⟩
  · rw [show -Hval + R.row.v + R.row.u = tau R.row by unfold tau Row.size; ring]
    exact ⟨le_rfl, le_rfl, hFormal_step hd, cap⟩

theorem test_rep (i : ℤ) :
    Rep (k R.row) R.leftLimit (R.firstTest i) (R.liftedTest i) := by
  have a := proj_contained (R.mem (lab_mesh (i+42))) R.row
  have b := proj_width R.row
  obtain ⟨m, e⟩ := (R.phase_mod (i+42)).symm
  unfold W at b e
  unfold leftLimit firstTest liftedTest
  refine ⟨?_, ?_, m, ?_⟩
  · unfold x
    linarith only [a.1]
  · unfold x
    linarith only [a.2,b]
  · rwa [add_sub_add_right_eq_sub]

theorem test_step (B : C.BlockContext) (he : B.exitMark = .row R.idx R.hi R.marked) (hd : k R.row ≤ 20) (i : ℤ) :
    |R.liftedTest (i+1) - R.liftedTest i| ≤ 38 := by
  rw [liftedTest, liftedTest, add_sub_add_right_eq_sub,
    show i+1+42 = i+42+1 by omega]
  exact (B.exit_steps he hd _).trans (by norm_num)

theorem test_decline (h : R.markSign = -1) (i : ℤ) :
    37 ≤ R.liftedTest i - R.liftedTest (i+42) := by
  rw [liftedTest, liftedTest, add_sub_add_right_eq_sub]
  linarith only [(R.phase_decline h (i+42)).1]

end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

def MovingPair (d : ℝ) (i : ℤ) (c : ℝ) : Prop :=
  B.FoldPair d (lab i) (lab (i+1)) c

private theorem interior_distance {i : ℤ} {s t : ℝ} (inside : B.LevelInside i)
    (hs : Mesh s) (ht : Mesh t) (l : lab i ≤ s) (a : s ≤ t) (u : t ≤ lab (i+1))
    (m : Middle (lab i) (lab (i+1))) :
    |B.entMark.projection t - B.entMark.projection s| ≤
      Hval + C.threshold - (84 - (t - s)) := by
  have hst := (middle_step m).2
  have e := inside m s hs l (a.trans u) (by linarith)
  have f := inside m t ht (l.trans a) u (by linarith)
  rw [show B.entMark.projection t - B.entMark.projection s =
    B.entMark.liftAt t - B.entMark.liftAt s by linarith only [e, f]]
  rcases B.entrance with h | ⟨j, hj, mark, h⟩
  · rw [h]
    change |C.w + t - (C.w + s)| ≤ Hval + C.threshold - (84 - (t - s))
    rw [abs_le]
    constructor <;> linarith [C.threshold_ge]
  let R : C.RowMark := ⟨j, hj, mark⟩
  rw [h]
  have hs_in := middle_in m l (a.trans u)
  have ht_in := middle_in m (l.trans a) u
  change |R.V t - R.V s| ≤ Hval + C.threshold - (84 - (t - s))
  exact R.substepV hs ht a (by linarith) (K := 84 - (t - s))
    (.inr (.inr ⟨le_rfl, by linarith, hs_in.1, hs_in.2, ht_in.1, ht_in.2⟩))

private theorem flat_count {s t : ℝ} (hs : Mesh s) (ht : Mesh t)
    (d : |B.entMark.projection t - B.entMark.projection s| ≤
      Hval + C.threshold - (84 - |t - s|))
    (e : B.FlatTest s t) :
    ((B.trackPath s).K:ℝ) = ((B.trackPath t).K:ℝ) := by
  obtain ⟨y, P, Q, hp, hq, hpq, g, h, c⟩ := e
  have loP : C.testGap ≤ Qval - P := by unfold testGap; linarith
  have loQ : C.testGap ≤ Qval - Q := by unfold testGap; linarith
  have a := B.count_greedy (B.track_spec hs) (B.backward_spec g.1) (fun j hj => loP.trans_lt (g.2 j hj))
  have b := B.count_greedy (B.track_spec ht) (B.backward_spec h.1) (fun j hj => loQ.trans_lt (h.2 j hj))
  rw [B.track_start, B.backward_end] at a b
  have p := g.2 0 (Nat.zero_le _)
  have q := h.2 0 (Nat.zero_le _)
  rw [B.track_start] at p q
  rw [abs_le] at d
  have z : above (B.entMark.projection t) (B.runBlockBackward y 0) =
      above (B.entMark.projection s) (B.runBlockBackward y 0) := by
    unfold above Cuts.ind
    rcases lt_abs.mp p with j | j <;> rcases lt_abs.mp q with k | k <;>
      split <;> split <;> first | rfl | linarith
  change above (B.trackPath t).z y = above (B.trackPath s).z y at c
  linarith only [a, b, z, c]

theorem nojump_moving {d : ℝ} {i : ℤ} {c : ℝ} (hm : @GoodMarks C)
    (h : B.sheet (i+1) = B.sheet i) (inside : B.LevelInside i) (ha : B.MovingPair d i c) :
    I (B.Z (i+1)) c - I (B.Z i) c = B.Kt (i+1) - B.Kt i := by
  rcases ha.2.2 with ⟨y,P,Q,pl,ql,eq,hy,hy',e⟩|⟨v,hv,z,m,mid,g,j,e⟩
  · exact e.trans (B.turn_nojump_pair hm h hy hy' pl ql eq)
  have hst := (middle_step mid).2
  have u : lab i ≤ v ∧ v ≤ lab (i+1) := by
    rcases z with a|a
    · exact a
    constructor <;> linarith
  have p := B.interior_distance inside (lab_mesh i) hv le_rfl u.1 u.2 mid
  rw [← abs_of_nonneg (sub_nonneg.mpr u.1)] at p
  have q := B.interior_distance inside hv (lab_mesh (i+1)) u.1 u.2 le_rfl mid
  rw [abs_sub_comm, ← abs_of_nonneg (sub_nonneg.mpr u.2), abs_sub_comm (lab (i+1)) v] at q
  have eq := (B.flat_count (lab_mesh i) hv p g).trans (B.flat_count (lab_mesh (i+1)) hv q j).symm
  unfold Z Kt
  rw [e, eq, sub_self, sub_self]

def BothTests (R : C.RowMark) (i : ℤ) : Prop :=
  ∃ c, ((c = R.firstTest i ∧ Guard (B.Z (i+1)) (R.firstTest i) (R.firstTest (i+1))
    R.row.size (R.liftedTest i) (R.liftedTest (i+1))) ∨
    (c = R.firstTest (i+1) ∧ Guard (B.Z i) (R.firstTest i) (R.firstTest (i+1))
    R.row.size (R.liftedTest i) (R.liftedTest (i+1)))) ∧
    B.MovingPair R.row.size i c ∧ B.MovingPair R.row.size i (c - R.row.size)

private theorem equal_range_row {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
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

theorem exclude_row_given_tests (hexit : B.exitMark = .row R.idx R.hi R.marked)
    (hd : k R.row ≤ 20) (hf : ∀ i, OwnFar (B.Z i) (R.firstTest i) R.row.size R.leftLimit (k R.row))
    (hpair : ∀ i, B.BothTests R i)
    (hspike : ∀ S : B.SheetSpike,
      Turn.J (B.Z (S.mid + 1)) (R.firstTest (S.mid + 1)) (R.liftedTest (S.mid + 1)) (k R.row) R.row.size -
        2 * B.Kt (S.mid + 1) =
      Turn.J (B.Z (S.mid - 1)) (R.firstTest (S.mid - 1)) (R.liftedTest (S.mid - 1)) (k R.row) R.row.size -
        2 * B.Kt (S.mid - 1)) : False := by
  have hm : @GoodMarks C := all_good
  have hs : R.markSign = -1 := by
    have e := B.exit_neg
    rw [hexit] at e
    exact e
  have hstep (m : ℤ) (h : B.sheet (m + 1) = B.sheet m) (hi : B.LevelInside m) :
      Turn.J (B.Z (m+1)) (R.firstTest (m+1)) (R.liftedTest (m+1)) (k R.row) R.row.size - 2 * B.Kt (m+1) =
      Turn.J (B.Z m) (R.firstTest m) (R.liftedTest m) (k R.row) R.row.size - 2 * B.Kt m := by
    obtain ⟨c, hc, a, b⟩ := hpair m
    have ht := Turn.transport (R.test_bounds hd) (R.test_rep m) (R.test_rep (m+1))
      (B.Z_in m) (B.Z_in (m+1)) (hf m).ordinary (hf (m+1)).ordinary (R.test_step B hexit hd m) hc
      ⟨a.1, b.1⟩ ⟨a.2.1, b.2.1⟩
      (B.nojump_moving hm h hi a) (B.nojump_moving hm h hi b)
    linarith only [ht]
  rcases B.sheet_mono_or_spike hm with hmono | hsp
  · obtain ⟨i, hn, inside⟩ := B.clean_real_of_mono hmono
    exact B.turn_half_contradiction hm (R.test_bounds hd) R.test_rep hf
      (R.test_decline hs i) (B.row_partner_gap hexit hd i) hn
      (fun m hm₀ hm₁ => hstep m (hn m hm₀ hm₁) (inside m hm₀ hm₁))
  · obtain ⟨S⟩ := hsp
    have hrange : S.start ≤ S.mid - 1 ∧ S.mid + 1 ≤ S.start + 42 := by
      have hst0 := S.hstart
      have hmi := S.hmid
      cases hpos : S.pos <;> simp only [hpos, Bool.false_eq_true, ite_true, ite_false] at hst0 hmi <;> omega
    let F (m : ℤ) :=
      Turn.J (B.Z m) (R.firstTest m) (R.liftedTest m) (k R.row) R.row.size - 2 * B.Kt m
    have hflat_step (m : ℤ) (hm1 : S.start ≤ m) (hm2 : m < S.start + 42)
        (hne1 : m ≠ S.mid - 1) (hne2 : m ≠ S.mid) : F (m + 1) = F m :=
      hstep m (by rw [S.sheet_flat (m + 1) (by omega) (by omega) (by omega),
        S.sheet_flat m hm1 (by omega) hne2]) (B.spike_level_inside S hm1 hm2)
    have hleft := equal_range_row (f := F) hrange.1
      (fun m a b => hflat_step m a (by omega) (by omega) (by omega))
    have hright := equal_range_row (f := F) hrange.2
      (fun m a b => hflat_step m (by omega) b (by omega) (by omega))
    have hsh_ends : B.sheet (S.start + 42) = B.sheet S.start := by
      rw [S.sheet_flat (S.start + 42) (by omega) le_rfl (by omega),
        S.sheet_flat S.start le_rfl (by omega) (by omega)]
    exact B.turn_half_contradiction_ends hm (R.test_bounds hd) R.test_rep hf
      (R.test_decline hs S.start) (B.row_partner_gap hexit hd S.start) hsh_ends
      (hright.trans ((hspike S).trans hleft))

end BlockContext
end C95.TwoRefContext
