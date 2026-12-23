module

public import C95.TurnAcross
public import C95.Sec5_OddCycles

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

def X (i : ℤ) : ℝ := B.entMark.projection (lab i)
def Z (i : ℤ) : ℝ := (B.trackPath (lab i)).z
def Kt (i : ℤ) : ℝ := ((B.trackPath (lab i)).K : ℝ)
def liftX (i : ℤ) : ℝ := B.entMark.liftAt (lab i) + (period i : ℝ) * B.entMark.width

def GoodMarks : Prop := ∀ R : C.RowMark, R.EdgeBounds ∧ (R.markSign = 1 → R.Rise)

theorem X_period (i : ℤ) : B.X (i+84) = B.X i := by simp only [X, lab_period]
theorem Z_period (i : ℤ) : B.Z (i+84) = B.Z i := by simp only [Z, lab_period]
theorem Kt_period (i : ℤ) : B.Kt (i+84) = B.Kt i := by simp only [Kt, lab_period]
theorem liftX_period (i : ℤ) :
    B.liftX (i+84) = B.liftX i + B.entMark.width := by
  rw [liftX, liftX, lab_period, period_succ, Int.cast_add, Int.cast_one]
  ring

theorem X_distance (i j : ℤ) :
    |B.X i - B.X j| ≤ B.entMark.width :=
  B.entrance_distance (lab_mesh i) (lab_mesh j)

theorem X_in (i : ℤ) : InStrip (B.X i) :=
  (B.entMark.prefix_projection (lab_mesh i)).2

theorem Z_in (i : ℤ) : InStrip (B.Z i) := (B.track_spec (lab_mesh i)).1 _ le_rfl

theorem X_anti (i : ℤ) :
    Qval-8 < |B.X (i+42) - B.X i| ∧
    |B.X (i+42) - B.X i| < B.entMark.width - (Qval-8) := by
  unfold X
  rcases B.entrance with e | ⟨j, hj, h, e⟩ <;> rw [e]
  · simp only [Mark.projection, Mark.width, add_sub_add_left_eq_sub, lab_anti]
    constructor <;> linarith
  · let R : C.RowMark := ⟨j, hj, h⟩
    have b := R.x_anti i
    change Qval - 8 < |R.x _ - R.x _| ∧ |R.x _ - R.x _| < W R.row - (Qval - 8)
    unfold W
    exact ⟨b.1, by linarith [b.2]⟩

theorem liftX_row {R : C.RowMark}
    (he : B.entMark = .row R.idx R.hi R.marked) (i : ℤ) :
    B.liftX i = R.phase i := by
  have hp := B.ent_pos
  rw [he] at hp
  change R.markSign = 1 at hp
  rw [liftX, he, RowMark.phase, RowMark.VPeriod, hp, mul_one]
  rfl

theorem liftX_initial (he : B.entMark = .init) (i : ℤ) :
    B.liftX i = C.w + loc i := by
  rw [liftX, he]
  change C.w + lab i + (period i : ℝ) * Hval = _
  rw [add_assoc, lab_unroll]

theorem liftX_step (hmarks : @GoodMarks C) (i : ℤ) :
    |B.liftX (i+1) - B.liftX i| ≤ 58 := by
  rcases B.entrance with he | ⟨j, hj, h, he⟩
  · rw [B.liftX_initial he, B.liftX_initial he, abs_le]
    constructor <;> linarith [loc_next i]
  · let R : C.RowMark := ⟨j, hj, h⟩
    rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
    exact R.phase_bound (hmarks R).1 i

theorem liftX_rising (hmarks : @GoodMarks C) {i j : ℤ} (ha : i+41 ≤ j) (hb : j ≤ i+42) :
    B.liftX i < B.liftX j ∨ B.liftX j-B.liftX i=B.X j-B.X i := by
  rcases B.entrance with he | ⟨p, hp, h, he⟩
  · rw [B.liftX_initial he, B.liftX_initial he, add_lt_add_iff_left]
    exact .inl (loc_strict (by omega))
  · let R : C.RowMark := ⟨p, hp, h⟩
    rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
    have he' := B.ent_pos
    rw [he] at he'
    unfold X;rw [he]
    exact (R.phase_rising he' ((hmarks R).2 he') ha hb).imp_right And.left

theorem X_mod (i : ℤ) :
    ∃ m : ℤ, B.liftX i - B.X i = (m : ℝ) * B.entMark.width := by
  obtain ⟨a, e⟩ := B.entrance_mod (lab i)
  refine ⟨a + period i, ?_⟩
  rw [liftX, X, Int.cast_add, add_mul, ← e]
  ring

def sheet (i : ℤ) : ℤ := Classical.choose (B.X_mod i)
theorem sheet_eq (i : ℤ) :
    B.liftX i - B.X i = (B.sheet i : ℝ) * B.entMark.width :=
  Classical.choose_spec (B.X_mod i)

theorem width_pos : 0 < B.entMark.width := by linarith [B.entrance_width.1]

theorem sheet_period (i : ℤ) : B.sheet (i+84) = B.sheet i + 1 := by
  have e := B.sheet_eq (i+84)
  rw [B.liftX_period, B.X_period] at e
  have h : (B.sheet (i+84) : ℝ) = (B.sheet i : ℝ) + 1 := by
    apply mul_right_cancel₀ B.width_pos.ne'
    rw [add_mul, one_mul]
    linarith [B.sheet_eq i]
  exact_mod_cast h

theorem step_eq (i : ℤ) :
    B.X (i+1) - B.X i = B.liftX (i+1) - B.liftX i +
      ((B.sheet i : ℝ) - (B.sheet (i+1) : ℝ)) * B.entMark.width := by
  rw [sub_mul]
  linarith [B.sheet_eq i, B.sheet_eq (i+1)]

theorem sheet_step (hmarks : @GoodMarks C) (i : ℤ) : |B.sheet (i+1) - B.sheet i| ≤ 1 := by
  have hu := abs_le.mp (B.X_distance (i+1) i)
  have hl := abs_le.mp (B.liftX_step hmarks i)
  have e := B.step_eq i
  have h : |(B.sheet (i+1) : ℝ) - (B.sheet i : ℝ)| < 2 := by
    rw [abs_lt]
    constructor
    · by_contra! hn
      have a := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤
        (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) by linarith) B.width_pos.le
      linarith [B.entrance_width.1]
    · by_contra! hn
      have a := mul_le_mul_of_nonneg_right (show
        (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) ≤ -2 by linarith) B.width_pos.le
      linarith [B.entrance_width.1]
  have ha : |B.sheet (i+1) - B.sheet i| < 2 := by exact_mod_cast h
  omega

theorem sheet_short_except (hmarks : @GoodMarks C) {i j : ℤ} (ha : i+41 ≤ j) (hb : j ≤ i+81)
    (ht : i % 84 = 83 ∧ j = i + 43 → ¬ B.entMark.Wrapped true)
    (hf : i % 84 = 41 ∧ j = i + 43 → ¬ B.entMark.Wrapped false) :
    B.sheet i ≤ B.sheet j := by
  by_contra! hn
  have a : (B.sheet j : ℝ) + 1 ≤ (B.sheet i : ℝ) := by
    exact_mod_cast (show B.sheet j + 1 ≤ B.sheet i by omega)
  have b := mul_le_mul_of_nonneg_right a B.width_pos.le
  rw [add_mul, one_mul] at b
  have hr : B.liftX i < B.liftX j := by
    by_cases m : j ≤ i+42
    · rcases B.liftX_rising hmarks ha m with h|h
      · exact h
      linarith [B.sheet_eq i,B.sheet_eq j,B.width_pos]
    rcases B.entrance with he | ⟨p,hp,h,he⟩
    · rw [B.liftX_initial he, B.liftX_initial he]
      exact add_lt_add_right (loc_strict (by omega)) _
    · let R : C.RowMark := ⟨p,hp,h⟩
      rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
      have he' := B.ent_pos
      rw [he] at he'
      exact R.beyond_except he' (by omega) hb
        (fun h' => by have := ht h'; rw [he] at this; exact this)
        (fun h' => by have := hf h'; rw [he] at this; exact this)
  linarith [hr, B.sheet_eq i, B.sheet_eq j,
    (abs_le.mp (B.X_distance j i)).2]

theorem sheet_mono_no43 (hmarks : @GoodMarks C) (i j : ℤ) (ha : i+41 ≤ j) (hne : j ≠ i+43) :
    B.sheet i ≤ B.sheet j := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, a+41 ≤ b → b ≠ a+43 → b-a ≤ (n:ℤ) → B.sheet a ≤ B.sheet b by
    exact this (j-i).toNat i j ha hne (by omega)
  intro n
  induction n with
  | zero => intro a b h _ h'; omega
  | succ n ih =>
    intro a b h hne' h'
    by_cases m : b ≤ a+81
    · exact B.sheet_short_except hmarks h m (fun c => (hne' c.2).elim) (fun c => (hne' c.2).elim)
    by_cases h84 : b = a+84
    · exact le_trans
        (B.sheet_short_except hmarks (i:=a) (j:=a+42) (by omega) (by omega) (by omega) (by omega))
        (B.sheet_short_except hmarks (i:=a+42) (j:=b) (by omega) (by omega) (by omega) (by omega))
    exact le_trans
      (B.sheet_short_except hmarks (i:=a) (j:=a+41) le_rfl (by omega) (by omega) (by omega))
      (ih (a+41) b (by omega) (by omega) (by omega))

theorem sheet_mono_of_not_wrapped (hmarks : @GoodMarks C)
    (hnw : ¬ B.entMark.Wrapped true ∧ ¬ B.entMark.Wrapped false)
    (i j : ℤ) (ha : i+41 ≤ j) :
    B.sheet i ≤ B.sheet j := by
  by_cases hne : j = i + 43
  · exact B.sheet_short_except hmarks ha (by omega) (fun _ => hnw.1) (fun _ => hnw.2)
  · exact B.sheet_mono_no43 hmarks i j ha hne

theorem X_step (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i) :
    |B.X (i+1) - B.X i| ≤ 58 := by
  rw [B.step_eq, h, sub_self, zero_mul, add_zero]
  exact B.liftX_step hmarks i

theorem X_smooth {i : ℤ} (h : B.sheet (i+1)=B.sheet i) (short : |lab i-lab (i+1)| ≤ 2)
    {K : ℝ} (mid : K ≤ 80 ∨ (5 / 3 < C.f ∧ K ≤ 81 - C.r ∧ C.CheapEdge (lab i) (lab (i+1))) ∨
      (K ≤ 83 ∧ Middle (lab i) (lab (i+1)))) :
    |B.X (i+1)-B.X i| ≤ Hval + C.threshold - K := by
  have cap : K ≤ 83 := by rcases mid with e | ⟨_, e, _⟩ | e <;> linarith [C.r_pos]
  rw [B.step_eq,h,sub_self,zero_mul,add_zero]
  rcases B.entrance with he | ⟨j,hj,m,he⟩
  · rw [B.liftX_initial he,B.liftX_initial he,abs_le]
    constructor <;>linarith [loc_next i, C.threshold_ge]
  let R : C.RowMark := ⟨j,hj,m⟩
  rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
  exact R.phase_smooth i short mid

theorem liftX_anti (i : ℤ) : B.liftX i < B.liftX (i+42) := by
  rcases B.entrance with he | ⟨p,hp,h',he⟩
  · rw [B.liftX_initial he, B.liftX_initial he]
    exact add_lt_add_right (loc_strict (by omega)) _
  let R : C.RowMark := ⟨p,hp,h'⟩
  rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
  have hp' := B.ent_pos
  rw [he] at hp'
  linarith [(R.phase_advance hp' i).1]

theorem X_grows (_hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+42) = B.sheet i) :
    B.X i < B.X (i+42) := by
  have a := B.sheet_eq (i+42)
  rw [h] at a
  have rise := B.liftX_anti i
  linarith [B.sheet_eq i]


theorem sheet_constant {i j : ℤ} (hij : i ≤ j)
    (h : ∀ m : ℤ, i ≤ m → m < j → B.sheet (m+1) = B.sheet m) :
    B.sheet j = B.sheet i := by
  suffices ∀ a : ℕ, i+(a:ℤ) ≤ j → B.sheet (i+(a:ℤ)) = B.sheet i by
    have e := this (j-i).toNat (by omega)
    rwa [show i + ((j-i).toNat : ℤ) = j by omega] at e
  intro a
  induction a with
  | zero => simp
  | succ n ih =>
    intro h'
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by omega)]
    exact ih (by omega)

theorem X_drop (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i + 1) :
    B.X (i+1) ≤ B.X i - B.entMark.width + 58 := by
  have e := B.step_eq i
  rw [h, Int.cast_add, Int.cast_one,
    show (B.sheet i:ℝ) - (B.sheet i + 1:ℝ) = -1 by ring, neg_one_mul] at e
  linarith [(abs_le.mp (B.liftX_step hmarks i)).2]

theorem X_rise (hmarks : @GoodMarks C) {i : ℤ} (h : B.sheet (i+1) = B.sheet i - 1) :
    B.X i + B.entMark.width - 58 ≤ B.X (i+1) := by
  have e := B.step_eq i
  rw [h, Int.cast_sub, Int.cast_one,
    show (B.sheet i:ℝ) - (B.sheet i - 1:ℝ) = 1 by ring, one_mul] at e
  linarith [(abs_le.mp (B.liftX_step hmarks i)).1]

theorem jump_partner (hmarks : @GoodMarks C)
    (hmono : ∀ a b : ℤ, a + 41 ≤ b → B.sheet a ≤ B.sheet b)
    {i : ℤ} (h : B.sheet (i+1) ≠ B.sheet i) (far : 8 < |B.X (i+1)-B.X (i+42)|) :
    above (B.X (i+1)) (B.X (i+42)) - above (B.X i) (B.X (i+42)) =
      (B.sheet i : ℝ) - (B.sheet (i+1) : ℝ) := by
  have hs := abs_le.mp (B.sheet_step hmarks i)
  have a := B.liftX_anti i
  have b : B.liftX (i+1) < B.liftX (i+42) := by
    rcases B.liftX_rising hmarks (i:=i+1) (j:=i+42) (by omega) (by omega) with g|g
    · exact g
    have hh : -8 ≤ B.liftX (i+42)-B.liftX (i+1) := by
      rcases B.entrance with he | ⟨j,hj,r,he⟩
      · rw [B.liftX_initial he,B.liftX_initial he]
        linarith [loc_strict (show i+1 < i+42 by omega)]
      let R : C.RowMark := ⟨j,hj,r⟩
      rw [B.liftX_row (R:=R) he,B.liftX_row (R:=R) he]
      have h' := B.ent_pos
      rw [he] at h'
      exact (R.phase_rising h' ((hmarks R).2 h') (show i+1+41 ≤ i+42 by omega) (by omega)).elim
        (fun h => by linarith) (fun a => a.2)
    rcases lt_abs.mp far with j|j <;>linarith
  have c := B.liftX_anti (i+42)
  rw [show i+42+42=i+84 by omega] at c
  rw [B.liftX_period] at c
  have l := hmono i (i+42) (by omega)
  have u := hmono (i+42) (i+84) (by omega)
  have l' := hmono (i+1) (i+42) (by omega)
  have u' := hmono (i+42) (i+1+84) (by omega)
  rw [B.sheet_period] at u u'
  have y := B.sheet_eq (i+1)
  have z := B.sheet_eq (i+42)
  rcases (show B.sheet (i+1) = B.sheet i + 1 ∨ B.sheet (i+1) = B.sheet i - 1 by omega) with e|e
  · rw [show B.sheet (i+42) = B.sheet i + 1 by omega,Int.cast_add,Int.cast_one,add_mul,one_mul] at z
    rw [e,Int.cast_add,Int.cast_one,add_mul,one_mul] at y
    have lo : B.X (i+1) ≤ B.X (i+42) := by linarith
    have hi : B.X (i+42) < B.X i := by linarith [B.sheet_eq i]
    simp only [above,Cuts.ind,ite_eq_right (not_lt.mpr lo),ite_eq_left hi,e,Int.cast_add,Int.cast_one]
    ring
  · rw [show B.sheet (i+42) = B.sheet i by omega] at z
    rw [e,Int.cast_sub,Int.cast_one,sub_mul,one_mul] at y
    have d : B.liftX (i+42) < B.liftX (i+1+84) := by
      rcases B.entrance with he | ⟨j,hj,r,he⟩
      · rw [B.liftX_initial he, B.liftX_initial he]
        exact add_lt_add_right (loc_strict (by omega)) _
      · let R : C.RowMark := ⟨j,hj,r⟩
        rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he]
        have h' := B.ent_pos
        rw [he] at h'
        change R.markSign = 1 at h'
        have hW : B.entMark.width = W R.row := by rw [he]; rfl
        have hgap : B.X (i+1) - B.X (i+42) = R.phase (i+1+84) - R.phase (i+42) := by
          have hp1 := B.liftX_period (i+1)
          rw [B.liftX_row (R:=R) he, B.liftX_row (R:=R) he] at hp1
          rw [B.liftX_row (R:=R) he] at y z
          linarith
        apply R.beyond_except h' (by omega) (by omega)
        · rintro ⟨h83, _⟩ hw
          obtain ⟨_, _, _, ov⟩ := R.wrapped_overlap true hw
          have hp42 : R.phase (i+42) = R.F 43 + (period (i+42) : ℝ) * W R.row := by
            rw [RowMark.phase, RowMark.VPeriod, h', mul_one]
            have hlab : lab (i+42) = 43 := by norm_num [lab, g, h83]
            rw [hlab, R.V_pos (show Half 43 from ⟨by norm_num [Qval], trivial⟩)]
          have hp1 : R.phase (i+1+84) = R.F 2 + ((period (i+42) : ℝ) + 1) * W R.row := by
            rw [RowMark.phase, RowMark.VPeriod, h', mul_one]
            have hmod : (i+1+84) % 84 = 42 := by omega
            have hper : period (i+1+84) = period (i+42) + 1 := by unfold period; omega
            have hlab : lab (i+1+84) = 2 := by norm_num [lab, g, hmod]
            rw [hlab, hper, Int.cast_add, Int.cast_one, R.V_pos Half.left]
          have hv : R.phase (i+1+84) - R.phase (i+42) = -(R.inc true 2 (Qval - 2) - R.markSign * W R.row) := by
            rw [hp1, hp42, h', one_mul]; unfold RowMark.inc RowMark.lift
            simp only [ite_true, show Qval - 2 = (43 : ℝ) by norm_num [Qval]]; ring
          rw [hgap, hv, abs_neg] at far
          linarith [ov.bound]
        · rintro ⟨h41, _⟩ hw
          obtain ⟨_, _, _, ov⟩ := R.wrapped_overlap false hw
          have hp42 : R.phase (i+42) = R.G 43 - W R.row / 2 + (period (i+42) : ℝ) * W R.row := by
            rw [RowMark.phase, RowMark.VPeriod, h', mul_one]
            have hlab : lab (i+42) = -2 := by norm_num [lab, g, h41]
            have hv := R.V_neg (show Half 43 from ⟨by norm_num [Qval], trivial⟩)
            rw [show (43 : ℝ) - Qval = -2 by norm_num [Qval], h', one_mul] at hv
            rw [hlab, hv]
          have hp1 : R.phase (i+1+84) = R.G 2 - W R.row / 2 + ((period (i+42) : ℝ) + 1) * W R.row := by
            rw [RowMark.phase, RowMark.VPeriod, h', mul_one]
            have hmod : (i+1+84) % 84 = 0 := by omega
            have hper : period (i+1+84) = period (i+42) + 1 := by unfold period; omega
            have hlab : lab (i+1+84) = -43 := by norm_num [lab, g, hmod]
            have hv := R.V_neg Half.left
            rw [show (2 : ℝ) - Qval = -43 by norm_num [Qval], h', one_mul] at hv
            rw [hlab, hper, Int.cast_add, Int.cast_one, hv]
          have hv : R.phase (i+1+84) - R.phase (i+42) = -(R.inc false 2 (Qval - 2) - R.markSign * W R.row) := by
            rw [hp1, hp42, h', one_mul]; unfold RowMark.inc RowMark.lift
            simp only [Bool.false_eq_true, ite_false, show Qval - 2 = (43 : ℝ) by norm_num [Qval]]; ring
          rw [hgap, hv, abs_neg] at far
          linarith [ov.bound]
    rw [B.liftX_period] at d
    have lo : B.X (i+42) < B.X (i+1) := by linarith
    have hi : B.X i ≤ B.X (i+42) := by linarith [B.sheet_eq i]
    simp only [above,Cuts.ind,ite_eq_left lo,ite_eq_right (not_lt.mpr hi),e,Int.cast_sub,Int.cast_one]
    ring

structure SheetSpike (B : C.BlockContext) where
  R : C.RowMark
  he : B.entMark = .row R.idx R.hi R.marked
  pos : Bool
  hw : R.Wrapped pos
  i₀ : ℤ
  hi₀ : i₀ % 84 = if pos then 83 else 41
  m : ℤ
  start : ℤ
  mid : ℤ
  hstart : start = if pos then i₀ + 41 else i₀ - 40
  hmid : mid = if pos then i₀ + 43 else i₀
  level : ℤ
  hlevel : level = if pos then m + 1 else m
  sheet_i₀ : B.sheet i₀ = m + 1
  sheet_dip : B.sheet (i₀ + 43) = m
  sheet_flat : ∀ j, start ≤ j → j ≤ start + 42 → j ≠ mid → B.sheet j = level
  sheet_mid : B.sheet mid = if pos then m else m + 1
  no_cut : ∀ j, start ≤ j → j < start + 42 → j % 84 ≠ 83
  X_bridge : |B.X (mid + 1) - B.X (mid - 1)| < 36

theorem sheet_mono_or_spike (hmarks : @GoodMarks C) :
    (∀ i j : ℤ, i + 41 ≤ j → B.sheet i ≤ B.sheet j) ∨ Nonempty B.SheetSpike := by
  by_cases hmono : ∀ i j : ℤ, i + 41 ≤ j → B.sheet i ≤ B.sheet j
  · exact .inl hmono
  right
  push Not at hmono
  obtain ⟨i₀, j₀, hij, hlt⟩ := hmono
  have hj₀ : j₀ = i₀ + 43 := by
    by_contra hne
    exact hlt.not_ge (B.sheet_mono_no43 hmarks i₀ j₀ hij hne)
  subst hj₀
  rcases B.entrance with hinit | ⟨p, hp, hm, he⟩
  · exfalso
    exact hlt.not_ge (B.sheet_short_except hmarks hij (by omega)
      (fun _ => by rw [hinit]; exact id) (fun _ => by rw [hinit]; exact id))
  let R : C.RowMark := ⟨p, hp, hm⟩
  have hsign : R.markSign = 1 := by have := B.ent_pos; rw [he] at this; exact this
  have hwrap : (i₀ % 84 = 83 ∧ R.Wrapped true) ∨ (i₀ % 84 = 41 ∧ R.Wrapped false) := by
    by_contra hnone
    push Not at hnone
    exact hlt.not_ge (B.sheet_short_except hmarks hij (by omega)
      (fun h => by rw [he]; exact hnone.1 h.1)
      (fun h => by rw [he]; exact hnone.2 h.1))
  let m := B.sheet (i₀ + 43)
  have hper127 : B.sheet (i₀ + 127) = m + 1 := by
    simpa only [show i₀ + 127 = i₀ + 43 + 84 by omega] using B.sheet_period (i₀ + 43)
  have hsi₀ : B.sheet i₀ = m + 1 := by
    have h1 := B.sheet_mono_no43 hmarks i₀ (i₀ + 85) (by omega) (by omega)
    have h2 := B.sheet_mono_no43 hmarks (i₀ + 85) (i₀ + 127) (by omega) (by omega)
    omega
  have hflat_hi : ∀ k, i₀ + 44 ≤ k → k ≤ i₀ + 83 → B.sheet k = m + 1 := by
    intro k hk1 hk2
    have h1 := B.sheet_mono_no43 hmarks i₀ k (by omega) (by omega)
    have h2 := B.sheet_mono_no43 hmarks k (i₀ + 127) (by omega) (by omega)
    omega
  have hflat_lo : ∀ k, i₀ - 40 ≤ k → k ≤ i₀ - 1 → B.sheet k = m := by
    intro k hk1 hk2
    have hp84 := B.sheet_period k
    have hhi := hflat_hi (k + 84) (by omega) (by omega)
    omega
  have h41 : B.sheet (i₀ + 41) = m + 1 := by
    have h1 := B.sheet_mono_no43 hmarks i₀ (i₀ + 41) (by omega) (by omega)
    have h2 := B.sheet_mono_no43 hmarks (i₀ + 41) (i₀ + 127) (by omega) (by omega)
    omega
  have h42 : B.sheet (i₀ + 42) = m + 1 := by
    have h1 := B.sheet_mono_no43 hmarks i₀ (i₀ + 42) (by omega) (by omega)
    have hs := abs_le.mp (B.sheet_step hmarks (i₀ + 42))
    rw [show i₀ + 42 + 1 = i₀ + 43 by omega] at hs
    omega
  have h1 : B.sheet (i₀ + 1) = m := by
    have h1' := B.sheet_mono_no43 hmarks (i₀ - 40) (i₀ + 1) (by omega) (by omega)
    have h2' := B.sheet_mono_no43 hmarks (i₀ + 1) (i₀ + 43) (by omega) (by omega)
    have := hflat_lo (i₀ - 40) le_rfl (by omega)
    omega
  have h2 : B.sheet (i₀ + 2) = m := by
    have h1' := B.sheet_mono_no43 hmarks (i₀ - 40) (i₀ + 2) (by omega) (by omega)
    have h2' := B.sheet_mono_no43 hmarks (i₀ + 2) (i₀ + 43) (by omega) (by omega)
    have := hflat_lo (i₀ - 40) le_rfl (by omega)
    omega
  have hW : B.entMark.width = W R.row := by rw [he]; rfl
  rcases hwrap with ⟨h83, hw⟩ | ⟨h41m, hw⟩
  · obtain ⟨hk41, _, hg1, ov⟩ := R.wrapped_overlap true hw
    have hk42 := R.k_le
    have hWlo : 131 < W R.row := by unfold W; linarith
    have hWhi : W R.row ≤ 132 := by unfold W; linarith
    have htop : Hval - 10 < B.X (i₀ + 43) := by
      have hlab : lab (i₀ + 43) = 2 := by
        have hmod : (i₀ + 43) % 84 = 42 := by omega
        norm_num [lab, g, hmod]
      have hx : B.X (i₀ + 43) = R.x 2 := by unfold X; rw [he, hlab]; rfl
      rw [hx]
      have := (ov.top (by norm_num [RowMark.beginTag])).1
      simpa only [RowMark.beginTag, ite_true] using this
    have hXhi : B.X (i₀ + 43) ≤ Hval := (B.X_in (i₀ + 43)).bounds.2
    have hrise := B.X_rise hmarks (i := i₀ + 42) (by rw [show i₀ + 42 + 1 = i₀ + 43 by omega, h42]; omega)
    rw [show i₀ + 42 + 1 = i₀ + 43 by omega, hW] at hrise
    have hX125_ub : B.X (i₀ + 42) ≤ 17 := by linarith
    have h83_per : period (i₀ + 43) = period i₀ + 1 := by unfold period; omega
    have h42_per : period (i₀ + 42) = period i₀ + 1 := by unfold period; omega
    have h44_per : period (i₀ + 44) = period i₀ + 1 := by unfold period; omega
    have hlab83 : lab i₀ = 43 := by norm_num [lab, g, h83]
    have hlab42 : lab (i₀ + 42) = -2 := by
      have : (i₀ + 42) % 84 = 41 := by omega
      norm_num [lab, g, this]
    have hlab43 : lab (i₀ + 43) = 2 := by
      have : (i₀ + 43) % 84 = 42 := by omega
      norm_num [lab, g, this]
    have hlab44 : lab (i₀ + 44) = 3 := by
      have : (i₀ + 44) % 84 = 43 := by omega
      norm_num [lab, g, this]
    have hH43 : Half 43 := ⟨by norm_num [Qval], trivial⟩
    have hH3 : Half 3 := ⟨by norm_num [Qval], trivial⟩
    have hL83 : B.liftX i₀ = R.F 43 + (period i₀ : ℝ) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab83, R.V_pos hH43]
    have hL42 : B.liftX (i₀ + 42) = R.G 43 - W R.row / 2 + ((period i₀ : ℝ) + 1) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab42, h42_per,
        Int.cast_add, Int.cast_one]
      have hv := R.V_neg hH43
      rw [show (43 : ℝ) - Qval = -2 by norm_num [Qval], hsign, one_mul] at hv
      rw [hv]
    have hL43 : B.liftX (i₀ + 43) = R.F 2 + ((period i₀ : ℝ) + 1) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab43, h83_per,
        Int.cast_add, Int.cast_one, R.V_pos Half.left]
    have hL44 : B.liftX (i₀ + 44) = R.F 3 + ((period i₀ : ℝ) + 1) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab44, h44_per,
        Int.cast_add, Int.cast_one, R.V_pos hH3]
    have hsh83 := B.sheet_eq i₀
    have hsh42 := B.sheet_eq (i₀ + 42)
    have hsh43 := B.sheet_eq (i₀ + 43)
    have hsh44 := B.sheet_eq (i₀ + 44)
    rw [hsi₀, hW] at hsh83
    rw [h42, hW] at hsh42
    rw [hW] at hsh43
    rw [hflat_hi (i₀ + 44) le_rfl (by omega), hW] at hsh44
    have hF32 := abs_le.mp (R.end_substep_F Half.left hH3 (by norm_num) (by norm_num) (K := 80) (.inl le_rfl))
    have hFG43 := abs_le.mp (R.nearby (.full hH43) (.full hH43) (by norm_num))
    have hF43_3 := abs_le.mp (R.F_bound (.full hH43) (.full hH3) (.inl (by norm_num)))
    norm_num [liftErr, loss] at hFG43 hF43_3
    have hth := C.threshold_le
    have hwg : W R.row - R.gutter < R.F 43 - R.F 2 := by
      have h' := hw
      unfold RowMark.Wrapped RowMark.inc RowMark.lift at h'
      rw [hsign, one_mul] at h'
      simpa only [ite_true, show Qval - 2 = (43 : ℝ) by norm_num [Qval]] using h'
    have hdiff_ub : B.X (i₀ + 44) - B.X (i₀ + 42) < 36 := by
      have h1' : B.X (i₀ + 44) - B.X (i₀ + 42) = R.F 3 - R.G 43 + W R.row / 2 := by
        linarith [hsh44, hsh42, hL44, hL42]
      unfold W at hwg h1'
      linarith [hF32.2, hFG43.2, hth, hg1, hwg, h1']
    have hdiff_lb : -36 < B.X (i₀ + 44) - B.X (i₀ + 42) := by
      have hX83 : B.X i₀ = B.X (i₀ + 43) + (R.F 43 - R.F 2 - W R.row) - W R.row := by
        have hm' : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm'] at hsh83
        linarith [hsh83, hsh43, hL83, hL43]
      have hX44_83 : B.X (i₀ + 44) - B.X i₀ = W R.row - (R.F 43 - R.F 3) := by
        linarith [hsh44, hsh83, hL44, hL83]
      have hX44_lb : -19 < B.X (i₀ + 44) := by
        unfold W at hX83 hX44_83 hwg hWlo hWhi
        linarith [htop, hwg, hg1, hF43_3.2, hX83, hX44_83, hWhi]
      linarith [hX125_ub, hX44_lb]
    exact ⟨⟨R, he, true, hw, i₀, by simp [h83], m, i₀ + 41, i₀ + 43, rfl, rfl, m + 1, rfl,
      hsi₀, rfl,
      fun j hj1 hj2 hne => by
        rcases (show j = i₀ + 41 ∨ j = i₀ + 42 ∨ (i₀ + 44 ≤ j ∧ j ≤ i₀ + 83) by omega) with
          rfl | rfl | ⟨a, b⟩
        · exact h41
        · exact h42
        · exact hflat_hi j a b,
      rfl,
      fun j hj1 hj2 => by omega,
      by rw [show i₀ + 43 + 1 = i₀ + 44 by omega, show i₀ + 43 - 1 = i₀ + 42 by omega]
         exact abs_lt.mpr ⟨hdiff_lb, hdiff_ub⟩⟩⟩
  · obtain ⟨hk41, _, hg1, ov⟩ := R.wrapped_overlap false hw
    have hk42 := R.k_le
    have hWlo : 131 < W R.row := by unfold W; linarith
    have hWhi : W R.row ≤ 132 := by unfold W; linarith
    have hbot : B.X i₀ < -Hval + 10 := by
      have hlab : lab i₀ = -2 := by norm_num [lab, g, h41m]
      have hx : B.X i₀ = R.x (-2) := by unfold X; rw [he, hlab]; rfl
      rw [hx]
      have := (ov.bottom (by norm_num [RowMark.endTag, Qval])).1
      simpa only [RowMark.endTag, Bool.false_eq_true, ite_false,
        show Qval - 2 - Qval = (-2 : ℝ) by norm_num [Qval]] using this
    have hXlo : -Hval ≤ B.X i₀ := (B.X_in i₀).bounds.1
    have hrise := B.X_rise hmarks (i := i₀) (by rw [h1, hsi₀]; omega)
    rw [hW] at hrise
    have hX42_lb : -17 ≤ B.X (i₀ + 1) := by linarith
    have hm1_per : period (i₀ - 1) = period i₀ := by unfold period; omega
    have h1_per : period (i₀ + 1) = period i₀ := by unfold period; omega
    have h43_per : period (i₀ + 43) = period i₀ + 1 := by unfold period; omega
    have hlabm1 : lab (i₀ - 1) = -3 := by
      have : (i₀ - 1) % 84 = 40 := by omega
      norm_num [lab, g, this]
    have hlab0 : lab i₀ = -2 := by norm_num [lab, g, h41m]
    have hlab1 : lab (i₀ + 1) = 2 := by
      have : (i₀ + 1) % 84 = 42 := by omega
      norm_num [lab, g, this]
    have hlab43 : lab (i₀ + 43) = -43 := by
      have : (i₀ + 43) % 84 = 0 := by omega
      norm_num [lab, g, this]
    have hH42 : Half 42 := ⟨by norm_num [Qval], trivial⟩
    have hH43 : Half 43 := ⟨by norm_num [Qval], trivial⟩
    have hLm1 : B.liftX (i₀ - 1) = R.G 42 - W R.row / 2 + (period i₀ : ℝ) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlabm1, hm1_per]
      have hv := R.V_neg hH42
      rw [show (42 : ℝ) - Qval = -3 by norm_num [Qval], hsign, one_mul] at hv
      rw [hv]
    have hL0 : B.liftX i₀ = R.G 43 - W R.row / 2 + (period i₀ : ℝ) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab0]
      have hv := R.V_neg hH43
      rw [show (43 : ℝ) - Qval = -2 by norm_num [Qval], hsign, one_mul] at hv
      rw [hv]
    have hL1 : B.liftX (i₀ + 1) = R.F 2 + (period i₀ : ℝ) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab1, h1_per,
        R.V_pos Half.left]
    have hL43 : B.liftX (i₀ + 43) = R.G 2 - W R.row / 2 + ((period i₀ : ℝ) + 1) * W R.row := by
      rw [B.liftX_row (R:=R) he, RowMark.phase, RowMark.VPeriod, hsign, mul_one, hlab43, h43_per,
        Int.cast_add, Int.cast_one]
      have hv := R.V_neg Half.left
      rw [show (2 : ℝ) - Qval = -43 by norm_num [Qval], hsign, one_mul] at hv
      rw [hv]
    have hshm1 := B.sheet_eq (i₀ - 1)
    have hsh0 := B.sheet_eq i₀
    have hsh1 := B.sheet_eq (i₀ + 1)
    have hsh43 := B.sheet_eq (i₀ + 43)
    rw [hflat_lo (i₀ - 1) (by omega) le_rfl, hW] at hshm1
    rw [hsi₀, hW] at hsh0
    rw [h1, hW] at hsh1
    rw [hW] at hsh43
    have hG43_42 := abs_le.mp (R.end_substep_G hH42 hH43 (by norm_num) (by norm_num) (K := 80) (.inl le_rfl))
    have hFG2 := abs_le.mp (R.nearby (.full Half.left) (.full Half.left) (by norm_num))
    have hG42_2 := abs_le.mp (R.G_bound (.full hH42) (.full Half.left) (.inl (by norm_num)))
    norm_num [liftErr, loss] at hFG2 hG42_2
    have hth := C.threshold_le
    have hwg : W R.row - R.gutter < R.G 43 - R.G 2 := by
      have h' := hw
      unfold RowMark.Wrapped RowMark.inc RowMark.lift at h'
      rw [hsign, one_mul] at h'
      simpa only [Bool.false_eq_true, ite_false, show Qval - 2 = (43 : ℝ) by norm_num [Qval]] using h'
    have hdiff_ub : B.X (i₀ + 1) - B.X (i₀ - 1) < 36 := by
      have h1' : B.X (i₀ + 1) - B.X (i₀ - 1) = R.F 2 - R.G 42 + W R.row / 2 := by
        linarith [hsh1, hshm1, hL1, hLm1]
      unfold W at hwg h1'
      linarith [hG43_42.2, hFG2.2, hth, hg1, hwg, h1']
    have hdiff_lb : -36 < B.X (i₀ + 1) - B.X (i₀ - 1) := by
      have hX43 : B.X (i₀ + 43) = B.X i₀ + W R.row - (R.G 43 - R.G 2 - W R.row) := by
        have hm' : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm'] at hsh0
        linarith [hsh0, hsh43, hL0, hL43]
      have hX43_m1 : B.X (i₀ + 43) - B.X (i₀ - 1) = W R.row - (R.G 42 - R.G 2) := by
        linarith [hsh43, hshm1, hL43, hLm1]
      have hXm1_ub : B.X (i₀ - 1) < 19 := by
        unfold W at hX43 hX43_m1 hwg hWlo hWhi
        linarith [hbot, hwg, hg1, hG42_2.2, hX43, hX43_m1, hWhi]
      linarith [hX42_lb, hXm1_ub]
    exact ⟨⟨R, he, false, hw, i₀, by simp [h41m], m, i₀ - 40, i₀, rfl, rfl, m, rfl,
      hsi₀, rfl,
      fun j hj1 hj2 hne => by
        rcases (show (i₀ - 40 ≤ j ∧ j ≤ i₀ - 1) ∨ j = i₀ + 1 ∨ j = i₀ + 2 by omega) with
          ⟨a, b⟩ | rfl | rfl
        · exact hflat_lo j a b
        · exact h1
        · exact h2,
      by simp [hsi₀],
      fun j hj1 hj2 => by omega,
      abs_lt.mpr ⟨hdiff_lb, hdiff_ub⟩⟩⟩

end C95.TwoRefContext.BlockContext
