module
public import C95.Sec3_4_Lift

@[expose] public section
noncomputable section
namespace C95.TwoRefContext.RowMark
variable {C : TwoRefContext} (R : C.RowMark)

private structure Charge (w : ℝ) (up : ℝ → Prop) (p q m : ℝ) : Prop where
  gap : m < |p-q|
  plus : up p → m < |p-q+w|
  minus : ¬up p → m < |p-q-w|

private def Reversed (up : ℝ → Prop) (z : ℝ) := ¬up (-z)
private def Ordered (up : ℝ → Prop) := ∀ {p q : ℝ}, p ≤ q → up q → up p

private theorem Charge.neg {w p q m : ℝ} {up : ℝ → Prop} (h : Charge w up p q m) :
    Charge w (Reversed up) (-p) (-q) m := by
  constructor
  · rw [show -p - -q = -(p-q) by ring,abs_neg];exact h.gap
  · intro hn
    simp only [Reversed, neg_neg] at hn
    rw [show -p - -q+w = -(p-q-w) by ring,abs_neg];exact h.minus hn
  · intro hn
    simp only [Reversed, neg_neg, not_not] at hn
    rw [show -p - -q-w = -(p-q+w) by ring,abs_neg];exact h.plus hn

private theorem winds {x w z : ℝ} (m : ModW w x z) (l : z-2*w < x)
    (r : x < z+w) (hw : 0 < w) : x = z ∨ x = z-w := by
  obtain ⟨j,e⟩ := m
  have a : (-2:ℝ) < j := by apply lt_of_mul_lt_mul_right _ hw.le;linarith
  have b : (j:ℝ) < 1 := by apply lt_of_mul_lt_mul_right _ hw.le;linarith
  have a' : -2 < j := by exact_mod_cast a
  have b' : j < 1 := by exact_mod_cast b
  rcases (show j=0 ∨ j= -1 by omega) with f|f <;>rw [f] at e <;>norm_num at e
  · left;linarith
  right;linarith

private theorem guard_arc {w p q z m : ℝ} {up : ℝ → Prop} (hw : 127 < w)
    (ord : Ordered up) (h : Charge w up p q 41) (j : Charge w up q p m)
    (e : ModW w (p-q) z) (d : |p-q| < 147) (lo : 37 ≤ z) (hi : z < 41) :
    p-q=z-w ∧ ¬up p ∧ m < z := by
  rw [abs_lt] at d
  have v : p-q=z-w := by
    rcases winds e (by linarith) (by linarith) (by linarith) with a|a
    · rcases lt_abs.mp h.gap with g|g <;>linarith
    exact a
  have t : ¬up p := by
    intro hp
    rcases lt_abs.mp (h.plus hp) with g|g <;>linarith
  have f : ¬up q := fun b => t (ord (by linarith) b)
  refine ⟨v,t,?_⟩
  rcases lt_abs.mp (j.minus f) with g|g <;>linarith

private structure Scene (w s a t b : ℝ) (up : ℝ → Prop) (j k : ℝ) : Prop where
  ord : Ordered up
  sm : InStrip s
  am : InStrip a
  tm : InStrip t
  bm : InStrip b
  save : j+k ≤ 12
  sa : |a-s| < 147
  sb : |s-b| < 147
  ta : |t-a| < 147
  tb : |t-b| < 147
  aS : Charge w up a s (41-j)
  bT : Charge w up b t (41-k)
  aT : Charge w up a t (45-j)
  bS : Charge w up b s (45-k)
  sB : Charge w up s b 41
  tA : Charge w up t a 41

private theorem Scene.reverse {w s a t b j k : ℝ} {up : ℝ → Prop}
    (h : Scene w s a t b up j k) : Scene w (-t) (-b) (-s) (-a) (Reversed up) k j := by
  refine ⟨?_,h.tm.neg,h.bm.neg,h.sm.neg,h.am.neg,by linarith [h.save],
    ?_,?_,?_,?_,h.bT.neg,h.aS.neg,h.bS.neg,h.aT.neg,h.tA.neg,h.sB.neg⟩
  · intro p q hpq hup hp
    exact hup (h.ord (neg_le_neg hpq) hp)
  · rw [neg_sub_neg];exact h.tb
  · rw [neg_sub_neg,abs_sub_comm];exact h.ta
  · rw [neg_sub_neg,abs_sub_comm];exact h.sb
  rw [neg_sub_neg];exact h.sa

private theorem Scene.jump {w s a t b j k X Y Z U : ℝ} {up : ℝ → Prop}
    (h : Scene w s a t b up j k) (hw : 127 < w)
    (hX : 33 ≤ X) (hY : -8 ≤ Y) (hZ : 37 ≤ Z) (hU : 37 ≤ U)
    (g : X+Z = Y+U) (e : X+Z < 74) (_cap : X+Z+180 < 2*w)
    (f : ModW w (a-s) X) (l : ModW w (t-b) Y)
    (arcs : (ModW w (t-a) Z ∧ ModW w (b-s) U) ∨
            (ModW w (s-b) Z ∧ ModW w (a-t) U)) : False := by
  have fa := winds f (by linarith [abs_lt.mp h.sa])
    (by linarith [abs_lt.mp h.sa]) (by linarith)
  have pay (fd : a-s=X) : 41-j < X := by
    rcases lt_abs.mp h.aS.gap with u|u <;>linarith
  rcases arcs with ⟨az,au⟩|⟨az,_⟩
  · obtain ⟨za,down,price⟩ := guard_arc hw h.ord h.tA h.aT az h.ta hZ (by linarith)
    have px := pay (fa.resolve_right (by intro r;linarith [h.sm.bounds,h.tm.bounds]))
    have lk : k < 6 := by linarith [h.save]
    have py : 41-k < Y := by
      have u := h.am.bounds
      have v := h.bm.bounds
      rcases winds l (by linarith [abs_lt.mp h.tb]) (by linarith) (by linarith) with a'|a'
      · rcases lt_abs.mp h.bT.gap with v|v <;>linarith
      have d : ¬up b := fun u => down (h.ord (by linarith) u)
      rcases lt_abs.mp (h.bT.minus d) with v|v <;>linarith
    have hbs : 45-k < U := by
      have v := winds au (by linarith [abs_lt.mp h.sb])
        (by linarith [abs_lt.mp h.sb]) (by linarith)
      rcases v with v|v
      · rcases lt_abs.mp h.bS.gap with m|m <;>linarith
      have pos : up b := by
        by_contra ht
        have g : ¬up s := fun hs => ht (h.ord (by linarith) hs)
        rcases lt_abs.mp (h.sB.minus g) with m|m <;>linarith
      rcases lt_abs.mp (h.bS.plus pos) with m|m <;>linarith
    linarith
  obtain ⟨zb,_,pr⟩ := guard_arc hw h.ord h.sB h.bS az h.sb hZ (by linarith)
  have px := pay (fa.resolve_right (by intro r;linarith [h.am.bounds,h.bm.bounds]))
  linarith [h.save]

private theorem Scene.bound {w s a t b j k X Y Z U J : ℝ} {up : ℝ → Prop}
    (h : Scene w s a t b up j k) (hw : 128 < w) (cap : w ≤ 132)
    (strong : 33 ≤ X ∨ 33 ≤ Y) (hX : -8 ≤ X) (hY : -8 ≤ Y)
    (hZ : 37 ≤ Z) (hU : 37 ≤ U)
    (g : X+Z = w-J) (e : Y+U = w-J)
    (f : ModW w (a-s) X) (l : ModW w (t-b) Y)
    (arcs : (ModW w (t-a) Z ∧ ModW w (b-s) U) ∨
            (ModW w (s-b) Z ∧ ModW w (a-t) U)) : J ≤ 58 := by
  by_contra! hJ
  rcases strong with h'|h'
  · exact h.jump (by linarith) h' hY hZ hU (by linarith) (by linarith) (by linarith) f l arcs
  apply h.reverse.jump (by linarith) h' hX hU hZ (by linarith) (by linarith) (by linarith)
  · rw [neg_sub_neg];exact l
  · rw [neg_sub_neg];exact f
  simp only [neg_sub_neg]
  rcases arcs with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨b,a⟩
  exact .inr ⟨b,a⟩

private def upAt (x : ℝ) : Prop := C.rule R.idx R.hi x = true

private theorem fixed_charge {t s m : ℝ} (hd : W R.row = R.row.size)
    (ht : Mesh t) (hs : Mesh s) (h : m ≤ C.Phi (s+C.height C.n t)) :
    Charge (W R.row) R.upAt (R.input t) (R.input s) m := by
  have cmp (b : Bool) : m < |R.input s+R.row.step b -
      (R.input t+R.row.step (C.rule R.idx R.hi (R.input t)))| := by
    have e := h.trans_lt (C.splice (C.bridge_step R.hi (R.controlled hs).path b)
      (C.fixed_suffix R.hi ht))
    rw [C.height_step R.hi t] at e
    exact e
  constructor
  · rw [abs_sub_comm]
    exact h.trans_lt (C.splice (R.controlled hs).path.bridge (C.fixed_suffix R.hi.le ht))
  · intro hup
    have u := cmp false
    unfold upAt at hup
    rw [hup,Row.step_up,Row.step_down,abs_sub_comm] at u
    rw [hd, Row.size]
    convert u using 2; ring
  · intro hdown
    have u := cmp true
    have e : C.rule R.idx R.hi (R.input t) = false := Bool.eq_false_iff.mpr hdown
    rw [e,Row.step_up,Row.step_down,abs_sub_comm] at u
    rw [hd, Row.size]
    convert u using 2;ring

private def deficit (C : TwoRefContext) (t : ℝ) := 6 - C.f + C.A t

private theorem age_large {s t : ℝ} (C : TwoRefContext)
    (ht : Mesh t) (h : |t| = 43) (hs : |s| = 2) :
    |t-s| - deficit C t ≤ C.Phi (s+C.height C.n t) := by
  let y := C.height C.n t
  have ty := C.track le_rfl ht
  have whole : Strip C.body (C.w+t) y := by simpa [y, Prefix,n] using ty.path
  have hf := C.f_lt
  have hr := C.r_lt
  have e := C.f_add_r
  have ao := C.A_bounds t
  unfold deficit
  change _ ≤ C.Phi (s+y)
  rcases C.endpoint_alternative whole with a|a
  · have c := C.central_test (s:=s) (by linarith [abs_sub t s] : |t-s| ≤ Hval)
      (show |t+y| ≤ 2 by linarith)
    rw [rho_eq_abs (by linarith [abs_sub t s])] at c
    linarith
  have v := C.outer_accuracy ht.1 whole.2 ty.control a
  have K : 37+2*C.f ≤ C.kappa C.U_main t := by
    rw [kappa,U_main,le_min_iff,le_min_iff]
    refine ⟨?_,?_,?_⟩ <;>linarith
  rw [C.phi_eq_min,le_min_iff]
  have z := abs_le.mp hs.le
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 43)).mp h with d|d
  · simp only [sgn, ite_eq_left (show 0<t by linarith), one_mul] at v
    rw [abs_of_pos (by linarith : 0<t-s), abs_of_pos (by linarith : 0<s+y)]
    constructor <;>linarith
  simp only [sgn, ite_eq_right (show ¬0<t by linarith), ite_eq_left (show t<0 by linarith), neg_one_mul] at v
  rw [abs_of_neg (by linarith : t-s<0), abs_of_neg (by linarith : s+y<0)]
  constructor <;>linarith

private theorem age_small (C : TwoRefContext) {t s : ℝ} (ht : Mesh t) (hs : Mesh s)
    (h : |t| = 2) (ho : t*s ≤ 0) (d : |t-s| = Qval) :
    41 ≤ C.Phi (s+C.height C.n t) := by
  have ty := C.track le_rfl ht
  have whole : Strip C.body (C.w+t) (C.height C.n t) := by simpa [Prefix,n] using ty.path
  have h' := C.inner_budget (by linarith : |t| ≤ Qval-10)
  have he : rho (t-s)=Qval := by rw [rho_eq_abs d.le,d]
  have ds := ht.1.dist hs.1
  rcases C.accurate_end ht.1 whole ty.control h'.1 h'.2 with g|g
  · linarith [C.central_test ds g]
  linarith [C.outer_test ht.1 ds (opposite_direction ho) g]

private theorem scene (hd : W R.row = R.row.size) {e : ℝ} (he : e=1 ∨ e= -1) :
    Scene (W R.row) (R.input (e*2)) (R.input (e*43)) (R.input (-e*2)) (R.input (-e*43))
      R.upAt (deficit C (e*43)) (deficit C (-e*43)) := by
  have ma : Mesh (e*43) := ⟨by rcases he with h|h <;>norm_num [Label,h,Qval],trivial⟩
  have mb : Mesh (-e*43) := ⟨by rcases he with h|h <;>norm_num [Label,h,Qval],trivial⟩
  have ms : Mesh (e*2) := ⟨by rcases he with h|h <;>norm_num [Label,h,Qval],trivial⟩
  have mt : Mesh (-e*2) := ⟨by rcases he with h|h <;>norm_num [Label,h,Qval],trivial⟩
  have joint {x y : ℝ} (hx : Mesh x) (hy : Mesh y) (d : 41 ≤ |x-y| ∧ |x-y| ≤ Qval) :
      |R.input x-R.input y| < 147 := by
    have u := (C.fixed_main R.hi.le hx hy).2
    rw [rho_eq_abs d.2] at u
    change |R.input x-R.input y| < _ at u
    linarith
  have tax {x y m : ℝ} (hx : Mesh x) (hy : Mesh y)
      (a : |x|=43 ∧ |y|=2 ∧ |x-y|=m) :
      Charge (W R.row) R.upAt (R.input x) (R.input y) (m-deficit C x) := by
    rw [←a.2.2]
    exact R.fixed_charge hd hx hy (age_large C hx a.1 a.2.1)
  have anti {x y : ℝ} (hx : Mesh x) (hy : Mesh y)
      (a : |x|=2 ∧ x*y≤0 ∧ |x-y|=Qval) :
      Charge (W R.row) R.upAt (R.input x) (R.input y) 41 :=
    R.fixed_charge hd hx hy (age_small C hx hy a.1 a.2.1 a.2.2)
  refine ⟨fun l h => (C.rule_spec R.hi).mono l h,
    (R.controlled ms).path.2,(R.controlled ma).path.2,(R.controlled mt).path.2,(R.controlled mb).path.2,?_,
    joint ma ms ?_,joint ms mb ?_,joint mt ma ?_,joint mt mb ?_,
    tax ma ms ?_,tax mb mt ?_,tax ma mt ?_,tax mb ms ?_,anti ms mb ?_,anti mt ma ?_⟩
  · have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2*C.f := C.total_deficit
    rcases he with h|h <;>norm_num [deficit,h,A] <;>linarith
  all_goals rcases he with h|h <;>norm_num [h,Qval]

private theorem diff_reverse {w p q x : ℝ} (m : ModW w (p-q) x) :
    ModW w (q-p) (-x) := by
  obtain ⟨j,e⟩ := m
  exact ⟨-j,by rw [Int.cast_neg,neg_mul,←e];ring⟩

theorem modular_data (hd : W R.row = R.row.size) :
    ModW (W R.row) (R.input 43-R.input 2) (R.F 43-R.F 2) ∧
    ModW (W R.row) (R.input (-2)-R.input (-43)) (R.G 43-R.G 2) ∧
    ModW (W R.row) (R.input (-2)-R.input 43) (W R.row/2+(R.G 43-R.F 43)) ∧
    ModW (W R.row) (R.input 43-R.input (-2)) (W R.row/2-(R.G 43-R.F 43)) ∧
    ModW (W R.row) (R.input (-43)-R.input 2) (W R.row/2-(R.F 2-R.G 2)) ∧
    ModW (W R.row) (R.input 2-R.input (-43)) (W R.row/2+(R.F 2-R.G 2)) := by
  have input (a : ℝ) : ModW (W R.row) (R.x a) (R.input a-R.row.u) := by
    unfold x projVal
    cases projBit R.row (R.input a)
    · exact ⟨0,by rw [Row.step_down];ring⟩
    exact ⟨1,by rw [hd,Row.step_up,Row.size];ring⟩
  have ss := (R.F_mod 2).trans (input 2)
  have aa := (R.F_mod 43).trans (input 43)
  have tt := (R.G_mod 43).trans ((input (43-Qval)).sub (ModW.refl (W R.row/2)))
  have bb := (R.G_mod 2).trans ((input (2-Qval)).sub (ModW.refl (W R.row/2)))
  rw [show (43:ℝ)-Qval= -2 by norm_num [Qval]] at tt
  rw [show (2:ℝ)-Qval= -43 by norm_num [Qval]] at bb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right] using (aa.sub ss).symm
  · simpa only [sub_sub_sub_cancel_right] using (tt.sub bb).symm
  · obtain ⟨n,en⟩ := (tt.sub aa).symm
    exact ⟨n,by rw [←en];ring⟩
  · obtain ⟨n,en⟩ := (aa.sub tt).symm
    exact ⟨n-1,by rw [Int.cast_sub,Int.cast_one,sub_mul,←en];ring⟩
  · obtain ⟨n,en⟩ := (bb.sub ss).symm
    exact ⟨n,by rw [←en];ring⟩
  obtain ⟨n,en⟩ := (ss.sub bb).symm
  exact ⟨n-1,by rw [Int.cast_sub,Int.cast_one,sub_mul,←en];ring⟩

theorem jump_large (strong : 33 ≤ R.markSign*(R.F (Qval-2)-R.F 2) ∨
    33 ≤ R.markSign*(R.G (Qval-2)-R.G 2)) (big : 38 < k R.row) :
    R.markSign*(R.F 2-R.G (Qval-2)+R.markSign*W R.row/2) ≤ 58 ∧
    R.markSign*(R.G 2-R.F (Qval-2)+R.markSign*W R.row/2) ≤ 58 := by
  have hw : 128 < W R.row := by unfold W;linarith
  have cap : W R.row ≤ 132 := by unfold W;linarith [R.k_le]
  have wd : W R.row = R.row.size := by
    have r := R.tau_gt
    unfold W k at hw ⊢
    rw [abs_of_nonneg (by rcases lt_abs.mp (show 38 < |tau R.row| by linarith) with g|g <;>linarith :
      0 ≤ tau R.row)]
    unfold tau;ring
  obtain ⟨f,g,ta,at',bs,sb⟩ := R.modular_data wd
  have le := R.outer_margin true
  have ri := R.outer_margin false
  have a := R.paired (.full .left)
  have b := R.paired (.full .right)
  have w : W R.row = Hval+k R.row := rfl
  norm_num [Qval, inc,lift,liftErr,loss,abs_le] at le ri a b strong ⊢
  rcases R.sign_cases with hp|hp
  · have h := R.scene wd (e:=1) (.inl rfl)
    norm_num at h
    rw [hp,one_mul,one_mul] at strong
    simp only [hp,one_mul] at le ri ⊢
    constructor
    · exact h.bound hw cap strong le ri (by linarith) (by linarith) (by ring) (by ring)
        f g (.inl ⟨ta,bs⟩)
    exact h.bound hw cap strong le ri (by linarith) (by linarith) (by ring) (by ring)
      f g (.inr ⟨sb,at'⟩)
  have h := R.scene wd (e:=-1) (.inr rfl)
  norm_num at h
  simp only [hp,neg_one_mul] at le ri strong ⊢
  constructor
  · exact h.bound hw cap strong.symm ri le (by linarith) (by linarith) (by ring) (by ring)
      (diff_reverse g) (diff_reverse f) (.inl ⟨sb,at'⟩)
  exact h.bound hw cap strong.symm ri le (by linarith) (by linarith) (by ring) (by ring)
    (diff_reverse g) (diff_reverse f) (.inr ⟨ta,bs⟩)
end C95.TwoRefContext.RowMark
