module


public import C95.Sec3_4_Lift

/-
Derived from Jing Qian, C95 (2026), revision 0e56915.
MIT license, reproduced in LICENSE.
This adaptation uses a signed recovery suffix, a backward separation test and a forced-step comparison.
-/

@[expose] public section
noncomputable section

namespace C95

def longDelta (w p z : ℝ) : ℝ :=
  if w < z - p then 1 else if w < p - z then -1 else 0

def descents (X : ℝ → ℝ) (pos : Bool) : ℝ :=
  ∑ j, above (X (oddCycle pos j)) (X (oddCycle pos (cycNext j)))

def J (w : ℝ) (X : ℝ → ℝ) (pos : Bool) : ℝ :=
  ∑ j, longDelta w (X (oddCycle pos j)) (X (oddCycle pos (cycNext j)))

theorem short_delta {w p z : ℝ} (h : |p - z| ≤ w) : longDelta w p z = 0 := by
  rw [abs_le] at h
  rw [longDelta, ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem J_exception (w : ℝ) (X : ℝ → ℝ) (pos : Bool)
    (h : ∀ s t, Mesh s → Mesh t → Across s t → |X s - X t| ≤ w) :
    J w X pos = longDelta w (X (oddCycle pos 0)) (X (oddCycle pos (cycNext 0))) := by
  apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
  intro i _ hi
  exact short_delta (h _ _ (odd_mesh _ _) (odd_mesh _ _) (odd_across pos hi))

theorem edge_count {p z w r : ℝ} (hw : 0 < w) (hr : 0 < r ∧ r < w)
    (hd : |z - p| ≤ 2 * w) (hm : ModW w (z - p) r) :
    z - p = r + (longDelta w p z - above p z) * w := by
  obtain ⟨m, e⟩ := hm
  rw [abs_le] at hd
  have ml : -3 < (m : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  have mu : (m : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  have hl : -3 < m := by exact_mod_cast ml
  have hu : m < 2 := by exact_mod_cast mu
  unfold longDelta above Cuts.ind
  rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 by omega) with h | h | h | h <;>
    rw [h] at e <;> norm_num at e <;> split_ifs <;> linarith

def EdgeGuard (half : Bool) (a b x e : ℝ) : Prop :=
  16 < b → if half then (e-a<b → 0 ≤ x) else (-b<e-a → x≤0)

private theorem short_count {p z w r : ℝ} (hw : 106 < w)
    (hr : -7 < r ∧ r < w+7)
    (h₁ : r ≤ 7 → -Hval ≤ z-p) (h₂ : w-7 ≤ r → z-p ≤ Hval)
    (hd : 33 < |z-p| ∧ |z-p| < Nval-33) (hm : ModW w (z-p) r) :
    z-p = r+(longDelta (w-7) p z - above p z)*w := by
  obtain ⟨m,e⟩ := hm
  have h := abs_lt.mp hd.2
  have ml : -3 < (m:ℝ) := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ w);linarith
  have mu : (m:ℝ) < 2 := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ w);linarith
  have l : -3 < m := by exact_mod_cast ml
  have u : m<2 := by exact_mod_cast mu
  have c : 7<r ∨ -Hval ≤ z-p := by rcases le_or_gt r 7 with a|a;exact .inr (h₁ a);exact .inl a
  have d : r<w-7 ∨ z-p ≤ Hval := by rcases le_or_gt (w-7) r with a|a;exact .inr (h₂ a);exact .inl a
  rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 by omega) with a|a|a|a <;>
    rw [a] at e <;>norm_num at e
  · have g : w-7<p-z := by rcases d with d|d <;>linarith
    rw [longDelta,ite_eq_right (by linarith),ite_eq_left g,above,Cuts.ind,ite_eq_left (by linarith)]
    linarith
  · have g : p-z≤w-7 := by rcases c with c|c <;>linarith
    have a : z<p := by rcases lt_abs.mp hd.1 with a|a <;>linarith
    rw [longDelta,ite_eq_right (by linarith),ite_eq_right (by linarith),above,Cuts.ind,ite_eq_left (by linarith)]
    linarith
  · have g : z-p≤w-7 := by rcases d with d|d <;>linarith
    have a : p<z := by rcases lt_abs.mp hd.1 with a|a <;>linarith
    rw [longDelta,ite_eq_right (by linarith),ite_eq_right (by linarith),above,Cuts.ind,ite_eq_right (by linarith)]
    linarith
  have g : w-7<z-p := by linarith
  rw [longDelta,ite_eq_left g,above,Cuts.ind,ite_eq_right (by linarith)]
  linarith

private theorem expanded_count {p z w r : ℝ} (hw : Hval ≤ w)
    (hr : 8 < r ∧ r < w-8)
    (hd : |z-p| < Nval-33) (hm : ModW w (z-p) r) :
    z-p = r+(longDelta (w+8) p z - above p z)*w := by
  have a := edge_count (by linarith : 0<w) ⟨by linarith,by linarith⟩
    (by linarith : |z-p| ≤ 2*w) hm
  have h : longDelta (w+8) p z = longDelta w p z := by
    obtain ⟨m,e⟩ := hm
    have h := abs_lt.mp hd
    have ml : -3 < (m:ℝ) := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ w);linarith
    have mu : (m:ℝ) < 2 := by apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ w);linarith
    have l : -3 < m := by exact_mod_cast ml
    have u : m<2 := by exact_mod_cast mu
    unfold longDelta
    rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 by omega) with b|b|b|b <;>
      rw [b] at e <;>norm_num at e <;>split_ifs <;>first | rfl | linarith
  rw [h];exact a

namespace TwoRefContext
variable {C : TwoRefContext} {t s : ℝ}

namespace RowMark
variable (R : C.RowMark)

theorem width_error : |R.row.size - W R.row| ≤ 40 := by
  have h := R.tau_gt
  unfold W k
  rcases le_total 0 (tau R.row) with e | e
  · rw [abs_of_nonneg e, abs_le]; unfold tau; constructor <;> linarith
  · rw [abs_of_nonpos e, abs_le]; unfold tau at *; constructor <;> linarith

theorem radius_info : R.radius < 20 ∧ (16 < R.radius → 106 < W R.row ∧ p0 R.row=0) := by
  have h := R.tau_gt
  by_cases p : 0 ≤ tau R.row
  · have e : R.radius=0 := by unfold radius W k;rw [abs_of_nonneg p];unfold tau;ring
    exact ⟨by linarith,by intro a;linarith⟩
  have z := p0_zero (lt_of_not_ge p)
  unfold radius W k
  rw [abs_of_neg (lt_of_not_ge p)]
  unfold tau at *
  exact ⟨by linarith,fun a => ⟨by linarith,z⟩⟩

def cut := if 16 < R.radius then W R.row - 7 else W R.row
def Sound (pos : Bool) : Prop :=
  R.markSign = -1 → R.gutter ≤ R.markSign * R.inc pos 2 (Qval-2)
def gate (pos : Bool) := if R.markSign = 1 ∧ R.inc pos 2 (Qval-2)≤0 then W R.row+8 else R.cut

theorem cut_info : Hval ≤ R.cut ∧ R.row.size ≤ R.cut ∧ W R.row - 7 ≤ R.cut ∧ R.cut ≤ W R.row := by
  have h := (width_bounds R.row).1
  have h₁ : Hval ≤ W R.row := by unfold W;linarith [R.k_nonneg]
  have h₂ : 2*R.radius = W R.row-R.row.size := by unfold radius;ring
  unfold cut;split
  · obtain ⟨v,_⟩ := R.radius_info.2 (by assumption)
    refine ⟨?_,?_,?_,?_⟩ <;>linarith
  exact ⟨h₁,h,by linarith,le_rfl⟩

theorem cut_gate (pos : Bool) : R.cut ≤ R.gate pos := by
  unfold gate;split <;>linarith [R.cut_info.2.2.2]

theorem wide_gate (hn : R.markSign = -1) (hp : Hval < R.row.size) (pos : Bool) : R.gate pos = W R.row := by
  have a : 0 ≤ tau R.row := by unfold tau;linarith
  have h : R.radius = 0 := by unfold radius W k;rw [abs_of_nonneg a];unfold tau;ring
  rw [gate,ite_eq_right (by intro x;linarith [x.1] : ¬(R.markSign=1 ∧ R.inc pos 2 (Qval-2)≤0)),
      cut,ite_eq_right (by linarith : ¬16<R.radius)]

theorem input_error (t : ℝ) :
    ∃ e : ℝ, |e - (R.row.u + R.radius)| ≤ R.radius ∧
      ModW (W R.row) (R.input t - e) (R.V t) ∧
      EdgeGuard false (R.row.u+R.radius) R.radius (R.input t) e := by
  have hm := (R.V_mod t).symm
  have hr := R.radius_nonneg
  rw [x, projVal] at hm
  cases h : projBit R.row (R.input t) <;> rw [h] at hm
  · refine ⟨R.row.u, abs_le.mpr ⟨by linarith, by linarith⟩, ModW.trans ?_ hm,?_⟩
    · exact ⟨0, by rw [Row.step_down, Int.cast_zero, zero_mul]; ring⟩
    intro _;simp only [Bool.false_eq_true,ite_false];intro;linarith
  have hrad : W R.row - R.row.size = 2 * R.radius := by unfold radius; ring
  refine ⟨R.row.u - (R.row.size - W R.row), abs_le.mpr ⟨by linarith, by linarith⟩,
    ModW.trans ?_ hm,?_⟩
  · exact ⟨-1, by rw [Row.step_up, Int.cast_neg, Int.cast_one, Row.size]; ring⟩
  intro a
  simp only [Bool.false_eq_true,ite_false]
  intro _
  simp only [projBit,(R.radius_info.2 a).2,decide_eq_true_eq] at h
  exact h.le

theorem output_errors :
    ∃ (a : ℝ) (half : Bool), ∀ t, ∃ e : ℝ, |e - a| ≤ R.radius ∧
      ModW (W R.row) (R.output t - e) (R.V t) ∧ EdgeGuard half a R.radius (R.output t) e := by
  let f := projBit R.row
  let g := C.rule R.idx R.hi
  have hr := R.radius_nonneg
  have hrad : W R.row - R.row.size = 2 * R.radius := by unfold radius; ring
  have aux (t : ℝ) (e : ℝ)
      (eq : e = (if f (R.input t) then (if g (R.input t) then 0 else W R.row-R.row.size)
                  else (if g (R.input t) then R.row.size-W R.row else 0))) :
      ModW (W R.row) (R.output t - e) (R.V t) := by
    have hm := (R.V_mod t).symm
    have eout : R.output t = R.input t + R.row.step (g (R.input t)) := C.height_step R.hi t
    rw [x,projVal] at hm
    change ModW _ (R.input t+R.row.step (f (R.input t))) _ at hm
    rw [eq,eout]
    apply ModW.trans _ hm
    cases f (R.input t) <;> cases g (R.input t) <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Row.step_up,Row.step_down,Row.size]
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num;ring⟩
    · exact ⟨-1,by norm_num;ring⟩
    exact ⟨0,by norm_num⟩
  have out (t : ℝ) : R.output t = R.input t + R.row.step (g (R.input t)) := C.height_step R.hi t
  by_cases h : ∃ x, f x = false ∧ g x = true
  · obtain ⟨x,hx,hx'⟩ := h
    have no (y : ℝ) (hy : f y=true) (hy' : g y=false) : False := by
      rcases le_total x y with h|h
      · exact Bool.noConfusion (hx.symm.trans (projBit_mono R.row h hy))
      exact Bool.noConfusion (hy'.symm.trans ((C.rule_spec R.hi).mono h hx'))
    refine ⟨-R.radius,true,fun t => ?_⟩
    cases a : f (R.input t) <;>cases b : g (R.input t)
    · exact ⟨0,by rw [abs_le];constructor <;>linarith,aux t 0 (by simp [a,b]),by intro;simp only [ite_true];intro;linarith⟩
    · refine ⟨_,?_,aux t (R.row.size-W R.row) (by simp [a,b]),?_⟩
      · rw [abs_le];constructor <;>linarith
      intro j; simp only [ite_true];intro _
      rw [out,b,Row.step_up]
      simp only [f,projBit,(R.radius_info.2 j).2,decide_eq_false_iff_not] at a
      linarith [R.row.hv]
    · exact (no _ a b).elim
    exact ⟨0,by rw [abs_le];constructor <;>linarith,aux t 0 (by simp [a,b]),by intro;simp only [ite_true];intro;linarith⟩
  refine ⟨R.radius,false,fun t => ?_⟩
  cases a : f (R.input t) <;>cases b : g (R.input t)
  · exact ⟨0,by rw [abs_le];constructor <;>linarith,aux t 0 (by simp [a,b]),by intro;simp only [Bool.false_eq_true,ite_false];intro;linarith⟩
  · exact (h ⟨_,a,b⟩).elim
  · refine ⟨_,?_,aux t (W R.row-R.row.size) (by simp [a,b]),?_⟩
    · rw [abs_le];constructor <;>linarith
    intro j; simp only [Bool.false_eq_true,ite_false];intro _
    rw [out,b,Row.step_down]
    simp only [f,projBit,(R.radius_info.2 j).2,decide_eq_true_eq] at a
    linarith [R.row.hu]
  exact ⟨0,by rw [abs_le];constructor <;>linarith,aux t 0 (by simp [a,b]),by intro;simp only [Bool.false_eq_true,ite_false];intro;linarith⟩

def raw (s t : ℝ) := R.V t - R.V s + (wrapBit s t : ℝ) * R.markSign * W R.row

theorem across_error (hs : Mesh s) (ht : Mesh t) (h : Across s t) :
    |R.raw s t - R.markSign * W R.row / 2| ≤ 1 + liftErr R.row false := by
  rcases h with ⟨a, b, e⟩ | ⟨a, b, e⟩
  · have l := Half.of_pos hs a
    have r := Half.of_neg ht b
    have d : |s - (t + Qval)| = 1 := by rw [abs_of_pos (by linarith)]; linarith
    have h' := R.nearby (.full l) (.full r) (by rw [d]; norm_num [Qval])
    rw [d, abs_sub_comm] at h'
    rw [raw, R.V_pos l, V, ite_eq_right b.not_gt, wrapBit, ite_eq_left ⟨a, b⟩,
      Int.cast_one, one_mul, show R.G (t + Qval) - R.markSign * W R.row / 2 - R.F s+
        R.markSign * W R.row - R.markSign * W R.row / 2 = R.G (t + Qval) - R.F s by ring]
    exact h'
  · have l := Half.of_neg hs a
    have r := Half.of_pos ht b
    have d : |t - (s + Qval)| = 0 := by rw [show t - (s + Qval) = 0 by linarith, abs_zero]
    have h' := R.nearby (.full r) (.full l) (by rw [d]; norm_num [Qval])
    rw [d] at h'
    rw [raw, R.V_pos r, V, ite_eq_right a.not_gt, wrapBit, ite_eq_right (by simp [a.not_gt]),
      Int.cast_zero, zero_mul, zero_mul, add_zero,
      show R.F t - (R.G (s + Qval) - R.markSign * W R.row / 2) - R.markSign * W R.row / 2 =
        R.F t - R.G (s + Qval) by ring]
    linarith

theorem raw_exception (pos : Bool) :
    R.raw (oddCycle pos 0) (oddCycle pos (cycNext 0)) = R.inc pos 2 (Qval - 2) := by
  obtain ⟨a, b, c, d⟩ := odd_exception
  unfold posCycle at a b
  unfold negCycle at c d
  cases pos
  · rw [c, d, show -Qval + 2 = 2 - Qval by ring, show (-2 : ℝ) = Qval - 2 - Qval by ring,
      raw, R.V_neg .right, R.V_neg .left, wrapBit, ite_eq_right (by norm_num [Qval])]
    simp [inc, lift]
  · rw [a, b, raw, R.V_pos .left, R.V_pos .right, wrapBit, ite_eq_right (by norm_num [Qval])]
    simp [inc, lift]

theorem raw_margin (pos : Bool) (j : OddIdx) (side : R.Sound pos) (hnw : ¬ R.Wrapped pos)
    (ok : ¬(R.markSign=1 ∧ R.inc pos 2 (Qval-2)≤0)) :
    let r := R.raw (oddCycle pos j) (oddCycle pos (cycNext j))
    (R.markSign = 1 ∧ R.gutter ≤ r ∧ r ≤ W R.row - R.gutter) ∨
    (R.markSign = -1 ∧ R.gutter ≤ -r ∧ -r ≤ W R.row - R.gutter) := by
  dsimp only
  have hgm := R.gutter_le
  by_cases h : j = 0
  · subst j
    rw [R.raw_exception]
    have hl : R.gutter ≤ R.markSign * R.inc pos 2 (Qval-2) := by
      rcases R.sign_cases with e|e
      · apply (R.outer_alternative pos).resolve_right
        intro h
        rw [e,one_mul] at h
        exact ok ⟨e,h.1⟩
      exact side e
    have hu : R.markSign * R.inc pos 2 (Qval - 2) ≤ W R.row - R.gutter := le_of_not_gt hnw
    rcases R.sign_cases with e | e
    · rw [e, one_mul] at hl hu; exact .inl ⟨e, hl, hu⟩
    · rw [e, neg_one_mul] at hl hu; exact .inr ⟨e, hl, hu⟩
  have he := abs_le.mp (R.across_error (odd_mesh _ _) (odd_mesh _ _) (odd_across pos h))
  unfold W liftErr at *
  have hl : loss false = 8 := rfl
  rcases R.sign_cases with hσ | hσ
  · rw [hσ, one_mul] at he
    exact .inl ⟨hσ, by linarith, by linarith⟩
  · rw [hσ, neg_one_mul] at he
    exact .inr ⟨hσ, by linarith, by linarith⟩
end RowMark

namespace Mark
variable (m : C.Mark)

def Sound (m : C.Mark) (pos : Bool) : Prop := match m with
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).Sound pos
  | _ => True

def Wrapped (m : C.Mark) (pos : Bool) : Prop := match m with
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).Wrapped pos
  | _ => False

theorem sound_pos (e : m.sign = 1) (pos : Bool) : m.Sound pos := by
  cases m with
  | init | final => trivial
  | row i hi hm =>
    change (RowMark.mk (C := C) i hi hm).markSign = 1 at e
    intro g;exfalso;linarith

def radius : C.Mark → ℝ
  | .init => 0
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).radius
  | .final => 7

def vertex (post : Bool) := if post then m.after else m.before
def actual (post : Bool) := C.height (m.vertex post)
def correction := if m.sign = 1 then (0 : ℝ) else m.width
def advance (s t : ℝ) :=
  m.liftAt t - m.liftAt s + (wrapBit s t : ℝ) * m.sign * m.width + m.correction

theorem sign_cases : m.sign = 1 ∨ m.sign = -1 := by
  cases m with
  | init => exact .inl rfl
  | final => exact .inr rfl
  | row i hi hm => exact (RowMark.mk (C := C) i hi hm).sign_cases

theorem width_ge : Hval ≤ m.width := by
  cases m with
  | init | final => exact le_rfl
  | row i hi hm => exact le_add_of_nonneg_right (abs_nonneg _)

theorem vertex_le (post : Bool) : m.vertex post ≤ C.n := by
  cases post
  · exact m.before_le
  · exact m.after_le

theorem odd_rho (pos : Bool) (i : OddIdx) :
    qval ≤ rho (oddCycle pos i - oddCycle pos (cycNext i)) := by
  by_cases h : i = 0
  · subst i
    obtain ⟨a, b, c, d⟩ := odd_exception
    unfold posCycle at a b
    unfold negCycle at c d
    cases pos <;> rw [rho_eq_abs (by norm_num [a, b, c, d, Qval])] <;> norm_num [a, b, c, d, Qval, qval]
  have d := (odd_across pos h).spec.2.2
  linarith

def gate (m : C.Mark) (pos : Bool) : ℝ := match m with
  | .init => Hval
  | .final => Hval
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).gate pos

private theorem edge_formula (post pos : Bool) (side : m.Sound pos) (hnw : ¬ m.Wrapped pos)
    (i : OddIdx) (c e f : ℝ) (half : Bool)
    (he : |e-c|≤m.radius) (hf : |f-c|≤m.radius)
    (gs : EdgeGuard half c m.radius (m.actual post (oddCycle pos i)) e)
    (gt : EdgeGuard half c m.radius (m.actual post (oddCycle pos (cycNext i))) f)
    (a : ModW m.width (m.actual post (oddCycle pos (cycNext i))-m.actual post (oddCycle pos i))
        (m.advance (oddCycle pos i) (oddCycle pos (cycNext i))+(f-e))) :
    m.actual post (oddCycle pos (cycNext i))-m.actual post (oddCycle pos i) =
     (m.advance (oddCycle pos i) (oddCycle pos (cycNext i))+(f-e))+
     (longDelta (m.gate pos) (m.actual post (oddCycle pos i)) (m.actual post (oddCycle pos (cycNext i)))-
      above (m.actual post (oddCycle pos i)) (m.actual post (oddCycle pos (cycNext i))))*m.width := by
  have h := odd_step_bounds pos i
  have z := odd_step_eq pos i
  have d := C.fixed_main (m.vertex_le post) (odd_mesh pos (cycNext i)) (odd_mesh pos i)
  rw [rho_sub_comm] at d
  have r := odd_rho pos i
  have sep : 33 < |m.actual post (oddCycle pos (cycNext i))-m.actual post (oddCycle pos i)| ∧
      |m.actual post (oddCycle pos (cycNext i))-m.actual post (oddCycle pos i)| < Nval-33 := by
    unfold actual;constructor <;>linarith
  have up := (C.track (m.vertex_le post) (odd_mesh pos i)).path.2.bounds
  have dn := (C.track (m.vertex_le post) (odd_mesh pos (cycNext i))).path.2.bounds
  let u := m.actual post (oddCycle pos i)
  let v := m.actual post (oddCycle pos (cycNext i))
  have guard (b : 16 < m.radius) :
      (f<e → -Hval ≤ v-u) ∧ (e<f → v-u ≤ Hval) := by
    specialize gs b
    specialize gt b
    change -Hval ≤ u ∧ u ≤ Hval at up
    change -Hval ≤ v ∧ v ≤ Hval at dn
    cases half <;>simp only [ite_true,ite_false,Bool.false_eq_true] at gs gt
    · change -m.radius<e-c → u≤0 at gs
      change -m.radius<f-c → v≤0 at gt
      constructor <;> intro t
      · linarith [gs (by linarith [abs_le.mp hf])]
      linarith [gt (by linarith [abs_le.mp he])]
    change e-c<m.radius → 0≤u at gs
    change f-c<m.radius → 0≤v at gt
    constructor <;>intro t
    · linarith [gt (by linarith [abs_le.mp he])]
    linarith [gs (by linarith [abs_le.mp hf])]
  have w := m.width_ge
  rw [abs_le] at he hf
  cases m with
  | init =>
    refine edge_count (w:=Hval) (by linarith : 0 < (Mark.init (C:=C)).width) ?_ (by linarith) a
    simp only [advance,radius,liftAt,sign,width,correction,ite_true,mul_one,add_zero] at he hf ⊢
    constructor <;> linarith
  | final =>
    refine edge_count (w:=Hval) (by linarith : 0 < (Mark.final (C:=C)).width) ?_ (by linarith) a
    have hc : (Mark.final (C:=C)).correction = Hval := by
      rw [correction,ite_eq_right (by norm_num [sign])];rfl
    simp only [advance,radius,liftAt,sign,width,hc] at he hf ⊢
    constructor <;> linarith
  | row j hj hm =>
    let R : C.RowMark := ⟨j,hj,hm⟩
    let adv := R.raw (oddCycle pos i) (oddCycle pos (cycNext i))+(if R.markSign=1 then 0 else W R.row)
    change ModW (W R.row) (v-u) (adv+(f-e)) at a
    change 33 < |v-u| ∧ |v-u| < Nval-33 at sep
    change -R.radius ≤ e-c ∧ e-c≤R.radius at he
    change -R.radius ≤ f-c ∧ f-c≤R.radius at hf
    change Hval ≤ W R.row at w
    change v-u=adv+(f-e)+(longDelta (R.gate pos) u v - above u v)*W R.row
    by_cases bad : R.markSign=1 ∧ R.inc pos 2 (Qval-2)≤0
    · have ov := (R.outer_alternative pos).resolve_left (by rw [bad.1,one_mul];linarith [R.gutter_pos,bad.2])
      have rr := ov.2.zero
      rw [RowMark.gate,ite_eq_left bad]
      have e0 : f-e=0 := by linarith
      by_cases nz : i=0
      · subst i
        have adv0 : adv=R.inc pos 2 (Qval-2) := by
          unfold adv; rw [R.raw_exception,ite_eq_left bad.1,add_zero]
        have actual : v-u=R.inc pos 2 (Qval-2)-W R.row := by
          obtain ⟨k,l,x,y⟩ := odd_exception
          unfold posCycle at k l
          unfold negCycle at x y
          have p := ov.2.before
          have q := ov.2.after
          unfold u v
          cases post <;> cases pos <;>
            simp only [k,l,x,y,RowMark.beginTag,RowMark.endTag,ite_true,ite_false,
              Bool.false_eq_true,show Qval-2-Qval=(-2:ℝ) by ring,show -Qval+2=2-Qval by ring] at p q ⊢ <;>
            first | exact p | exact q
        rw [adv0,e0,actual,longDelta,ite_eq_right (by linarith [abs_le.mp ov.2.bound]),
          ite_eq_right (by linarith [abs_le.mp ov.2.bound]),above,Cuts.ind,ite_eq_left (by linarith [abs_le.mp ov.2.bound])]
        linarith
      have z := abs_le.mp (R.across_error (odd_mesh _ _) (odd_mesh _ _) (odd_across pos nz))
      rw [bad.1,one_mul] at z
      apply expanded_count w _ sep.2 a
      unfold adv
      rw [ite_eq_left bad.1]
      unfold W liftErr at *
      have g : loss false=8 := rfl
      constructor <;> linarith
    have bounds : R.gutter ≤ adv ∧ adv ≤ W R.row-R.gutter := by
      unfold adv
      rcases R.raw_margin pos i side hnw bad with ⟨p,l,h⟩|⟨p,l,h⟩
      · rw [ite_eq_left p];constructor <;>linarith
      rw [ite_eq_right (by linarith : R.markSign≠1)];constructor <;>linarith
    rw [RowMark.gate,ite_eq_right bad,RowMark.cut]
    split
    · rename_i k
      have g := guard k
      have sl : 33 ≤ R.gutter ∨ 2*R.radius<R.gutter := by
        unfold RowMark.gutter
        rcases le_total 33 (2*R.radius+R.extra) with l|l
        · left;rw [min_eq_left l]
        right;rw [min_eq_right l];linarith [R.extra_pos]
      have br : 2*R.radius-7<R.gutter := by rcases sl with l|l <;>linarith [R.radius_info.1]
      apply short_count (R.radius_info.2 k).1 _ _ _ sep a
      · constructor <;>linarith
      · intro lo;exact g.1 (by linarith)
      intro hi;exact g.2 (by linarith)
    rename_i k
    have k' : 2*R.radius<R.gutter := by
      exact lt_min (by linarith) (by linarith [R.extra_pos])
    exact edge_count (by linarith) ⟨by linarith,by linarith⟩ (by linarith) a

theorem advance_mod (s t : ℝ) : ModW m.width (m.advance s t) (m.liftAt t - m.liftAt s) := by
  rcases m.sign_cases with h | h
  · exact ⟨wrapBit s t, by rw [advance, correction, ite_eq_left h, h]; ring⟩
  · exact ⟨1 - wrapBit s t, by
      rw [advance, correction, ite_eq_right (by linarith : m.sign ≠ 1), h, Int.cast_sub, Int.cast_one]
      ring⟩

theorem sum_advance (pos : Bool) :
    (∑ i, m.advance (oddCycle pos i) (oddCycle pos (cycNext i))) =
      ((M : ℝ) - m.sign) / 2 * m.width := by
  unfold advance
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_next_sub (fun i => m.liftAt (oddCycle pos i)), ← Finset.sum_mul, ← Finset.sum_mul,
    sum_wrap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases m.sign_cases with h | h <;> norm_num [correction, h, M]
  ring

private theorem final_error (ht : Mesh t) :
    ∃ e : ℝ, |e - 0| ≤ 7 ∧ ModW Hval (C.height C.n t - e) (-t) := by
  have tr := C.track (i := C.n) le_rfl ht
  have hb := C.main_budget ht.1
  have he := C.accurate_end ht.1 (by simpa [Prefix, n] using tr.path)
    tr.control hb.1 hb.2
  rcases (accurate_iff ht.1).mp he with h | h
  · refine ⟨C.height C.n t - -t, by rw [sub_zero]; linarith, ?_⟩
    exact ⟨0, by simp⟩
  · refine ⟨C.height C.n t - (sgn t * Hval - t), by rw [sub_zero]; linarith, ?_⟩
    rcases ht.1.cases with h | h
    · exact ⟨1, by rw [sgn, ite_eq_left (by linarith : 0<t), Int.cast_one]; ring⟩
    · exact ⟨-1, by rw [sgn, ite_eq_right (by linarith : ¬0<t), ite_eq_left (by linarith : t<0),
        Int.cast_neg, Int.cast_one]; ring⟩

theorem vertex_errors (post : Bool) :
    ∃ (c : ℝ) (half : Bool), ∀ t, Mesh t → ∃ e : ℝ, |e-c| ≤ m.radius ∧
      ModW m.width (m.actual post t-e) (m.liftAt t) ∧ EdgeGuard half c m.radius (m.actual post t) e := by
  cases m with
  | init =>
    refine ⟨0,false,fun t ht => ⟨0,by norm_num [radius],?_,by norm_num [EdgeGuard,radius]⟩⟩
    cases post <;> change ModW Hval (C.height 0 t - 0) (C.w + t) <;>
      rw [C.height_start ht, sub_zero] <;> exact ModW.refl _
  | final =>
    refine ⟨0,false,fun t ht => ?_⟩
    obtain ⟨e,d,p⟩ := final_error ht
    cases post <;> exact ⟨e,d,p,by norm_num [EdgeGuard,radius]⟩
  | row i hi hm =>
    let R : C.RowMark := ⟨i, hi, hm⟩
    cases post
    · exact ⟨R.row.u + R.radius,false,fun t _ => R.input_error t⟩
    · obtain ⟨x,b,hx⟩ := R.output_errors
      exact ⟨x,b,fun t _ => hx t⟩

theorem descent_count (post pos : Bool) (side : m.Sound pos) (hnw : ¬ m.Wrapped pos) :
    descents (m.actual post) pos = ((M : ℝ) - m.sign) / 2 + J (m.gate pos) (m.actual post) pos := by
  obtain ⟨c, half,h⟩ := m.vertex_errors post
  have err (i : OddIdx) := h _ (odd_mesh pos i)
  choose E hE hmod g using err
  let X (i : OddIdx) := m.actual post (oddCycle pos i)
  have hw : 0 < m.width := by linarith [m.width_ge]
  have edge (i : OddIdx) :
      X (cycNext i) - X i =
        m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) + (E (cycNext i) - E i) +
        (longDelta (m.gate pos) (X i) (X (cycNext i)) - above (X i) (X (cycNext i))) * m.width := by
    apply m.edge_formula post pos side hnw i c (E i) (E (cycNext i)) half (hE i) (hE (cycNext i)) (g i) (g (cycNext i))
    · obtain ⟨j, hj⟩ := ((hmod (cycNext i)).sub (hmod i)).trans
        (m.advance_mod (oddCycle pos i) (oddCycle pos (cycNext i))).symm
      exact ⟨j, by rw [← hj]; ring⟩
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => edge i)
  rw [sum_next_sub, Finset.sum_add_distrib, Finset.sum_add_distrib, m.sum_advance,
    sum_next_sub, ← Finset.sum_mul, Finset.sum_sub_distrib] at sum
  change 0 = _ + 0 + (J (m.gate pos) (m.actual post) pos - descents (m.actual post) pos) * m.width at sum
  apply mul_right_cancel₀ hw.ne'
  linarith

theorem init_J (C : TwoRefContext) (pos : Bool) : J Hval (C.height 0) pos = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply short_delta
  rw [C.height_start (odd_mesh pos i), C.height_start (odd_mesh pos (cycNext i)),
    add_sub_add_left_eq_sub]
  exact (odd_mesh pos i).1.dist (odd_mesh pos (cycNext i)).1
end Mark

def fixedBit (C : TwoRefContext) (t : ℝ) (i : ℕ) : Bool :=
  if hi : i < C.n then C.rule i hi (C.height i t) else false

theorem fixed_moves (C : TwoRefContext) (t : ℝ) (lo stop : ℕ) :
    C.Moves lo stop (fun j => C.height j t) (C.fixedBit t) := by
  intro j _ _ hj
  rw [fixedBit, dite_eq_left hj]
  exact C.height_step hj t

namespace BlockContext
variable (B : C.BlockContext)

abbrev ent := C.height B.entVertex
abbrev exitHeight := C.height B.exitVertex
def Jent (pos : Bool) := J (B.entMark.gate pos) B.ent pos
def Jexit (pos : Bool) := J (B.exitMark.gate pos) B.exitHeight pos

theorem ent_descents (pos : Bool) (hnw : ¬ B.entMark.Wrapped pos) :
    descents B.ent pos = ((M : ℝ) - 1) / 2 + B.Jent pos := by
  have h := B.entMark.descent_count true pos (B.entMark.sound_pos B.ent_pos pos) hnw
  rw [B.ent_pos] at h
  exact h

theorem exit_descents (pos : Bool) (side : B.exitMark.Sound pos) (hnw : ¬ B.exitMark.Wrapped pos) :
    descents B.exitHeight pos = ((M : ℝ) - (-1)) / 2 + B.Jexit pos := by
  have h := B.exitMark.descent_count false pos side hnw
  rw [B.exit_neg] at h
  exact h

theorem conserved (pos : Bool) : descents B.ent pos = descents B.exitHeight pos := by
  let count (i : OddIdx) := C.K (C.fixedBit (oddCycle pos i)) B.entVertex B.exitVertex
  have edge (i : OddIdx) :
      above (B.exitHeight (oddCycle pos i)) (B.exitHeight (oddCycle pos (cycNext i))) -
      above (B.ent (oddCycle pos i)) (B.ent (oddCycle pos (cycNext i))) =
        count i - count (cycNext i) := by
    apply C.count_forward B.ordered B.exit_le B.unmarked (C.fixed_moves _ _ _) (C.fixed_moves _ _ _)
    · intro j _ hu
      have hj : j < C.n := hu.trans_le B.exit_le
      exact ⟨C.rule j hj, (C.rule_spec hj).mono, by rw [fixedBit, dite_eq_left hj],
        by rw [fixedBit, dite_eq_left hj]⟩
    · intro j _ hu
      have h := C.fixed_main (hu.trans B.exit_le) (odd_mesh pos i) (odd_mesh pos (cycNext i))
      unfold hStar
      constructor <;> linarith [Mark.odd_rho pos i]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => edge i)
  have hz := sum_next_sub count
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hz
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hz, sub_self, sub_eq_zero] at h
  exact h.symm

theorem J_change_ok (pos : Bool) (hnw_ent : ¬ B.entMark.Wrapped pos)
    (side : B.exitMark.Sound pos) (hnw_exit : ¬ B.exitMark.Wrapped pos) :
    B.Jent pos - B.Jexit pos = 1 := by
  linarith [B.conserved pos, B.ent_descents pos hnw_ent, B.exit_descents pos side hnw_exit]
end BlockContext


def Outer (C : TwoRefContext) (t y : ℝ) := Hval - C.f < |t + y|
def EndsOuter (C : TwoRefContext) (t : ℝ) := C.Outer t (C.height C.n t)

theorem tracked_alt (ht : Mesh t) :
    |t + C.height C.n t| < C.r ∨ C.EndsOuter t :=
  C.endpoint_alternative (by simpa [Prefix, n] using (C.track (i := C.n) le_rfl ht).path)

namespace RowMark
variable (R : C.RowMark)

abbrev bit (t : ℝ) := C.rule R.idx R.hi (R.input t)

theorem step (t : ℝ) : R.output t = R.input t + R.row.step (R.bit t) := C.height_step R.hi t
theorem mem (ht : Mesh t) : InStrip (R.input t) := (R.controlled ht).path.2

theorem can (ht : Mesh t) : C.Can C.U_main R.idx R.hi t (R.input t) (R.bit t) := by
  have h := (C.rule_spec R.hi).valid (indexOf t)
  rw [index_val ht] at h
  exact h

theorem cap_le (C : TwoRefContext) (t : ℝ) : C.kappa C.U_main t ≤ C.U_main := min_le_right _ _

theorem high_up (hs : Mesh s)
    (h : R.cut < R.input t - R.input s) (hb : R.bit t = true) :
    ∃ y, Mesh y ∧ R.input t ≤ R.input y ∧ R.input y < R.row.u - Hval + C.kappa C.U_main y ∧
      R.input t - R.input s - R.row.size < C.kappa C.U_main y - R.row.v := by
  have lo := (R.mem hs).bounds.1
  have hw := R.cut_info.2.1
  have hp : 0 < R.input t := by linarith [R.cut_info.1]
  obtain ⟨j, hj, hf⟩ := C.forced_up (C.rule_spec R.hi) hp hb
  let y := j.valR
  have ey : indexOf y = j := MeshIdx.injective (index_val j.mesh)
  have he : C.fixedY R.idx j = R.input y := by rw [input, height, ey]
  rw [he] at hj
  change ¬ C.Can C.U_main R.idx R.hi y (C.fixedY R.idx j) false at hf
  rw [he] at hf
  have legal : R.row.Legal (R.input y) false := by
    rw [Row.legal_down (R.mem j.mesh)]
    unfold Row.size at hw
    linarith [R.row.hv]
  obtain ⟨hr, hr', hg⟩ := C.violation R.hi C.main_valid (R.controlled j.mesh) legal hf
  change R.input y < C.own y R.idx at hr'
  have hrl := C.ref_legal y R.hi
  rw [hr, Bool.not_false, Row.legal_up ((C.own y).mem _ R.hi.le)] at hrl
  rw [gap, abs_of_neg (sub_neg.mpr hr')] at hg
  change Nval - C.kappa C.U_main y < -(R.input y - C.own y R.idx) + R.row.size at hg
  change C.own y R.idx ≤ Hval - R.row.v at hrl
  refine ⟨y, j.mesh, hj, ?_⟩
  unfold Row.size at hg ⊢
  constructor <;> linarith

theorem low_down (ht : Mesh t)
    (h : R.cut < R.input t - R.input s) (hb : R.bit s = false) :
    ∃ y, Mesh y ∧ R.input y ≤ R.input s ∧ Hval - R.row.v - C.kappa C.U_main y < R.input y ∧
      R.input t - R.input s - R.row.size < C.kappa C.U_main y - R.row.u := by
  have hi := (R.mem ht).bounds.2
  have hw := R.cut_info.2.1
  have hp : R.input s < 0 := by linarith [R.cut_info.1]
  obtain ⟨j, hj, hf⟩ := C.forced_down (C.rule_spec R.hi) hp hb
  let y := j.valR
  have ey : indexOf y = j := MeshIdx.injective (index_val j.mesh)
  have he : C.fixedY R.idx j = R.input y := by rw [input, height, ey]
  rw [he] at hj
  change ¬ C.Can C.U_main R.idx R.hi y (C.fixedY R.idx j) true at hf
  rw [he] at hf
  have legal : R.row.Legal (R.input y) true := by
    rw [Row.legal_up (R.mem j.mesh)]
    unfold Row.size at hw
    linarith [R.row.hu]
  obtain ⟨hr, hr', hg⟩ := C.violation R.hi C.main_valid (R.controlled j.mesh) legal hf
  change C.own y R.idx < R.input y at hr'
  have hrl := C.ref_legal y R.hi
  rw [hr, Bool.not_true, Row.legal_down ((C.own y).mem _ R.hi.le)] at hrl
  rw [gap, abs_of_pos (sub_pos.mpr hr')] at hg
  change Nval - C.kappa C.U_main y < R.input y - C.own y R.idx + R.row.size at hg
  change R.row.u - Hval ≤ C.own y R.idx at hrl
  refine ⟨y, j.mesh, hj, ?_⟩
  unfold Row.size at hg ⊢
  constructor <;> linarith

theorem retained (ht : Mesh t) (hs : Mesh s) (h : R.cut < R.output t - R.output s)
    (safety : W R.row < R.output t-R.output s ∨ 15 ≤ rho (t-s)) :
    R.cut < R.input t - R.input s ∧ R.bit t = R.bit s ∧
    R.input t - R.input s - R.row.size < C.U_main := by
  rw [R.step, R.step] at h safety
  have hd := R.cut_info.2.1
  have hn := (width_bounds R.row).2.1
  have hv := strip_distance (R.mem ht) (R.mem hs)
  have eq : R.bit t = R.bit s := by
    by_contra he
    cases ht' : R.bit t <;> cases hs' : R.bit s <;> rw [ht', hs'] at h he <;>
      try contradiction
    · rw [Row.step_down, Row.step_up] at h
      unfold Row.size at hn
      have t₀ := R.cut_info.2.2.1
      have p : |R.input t-R.input s| < Nval-rho (t-s)+8 := (C.fixed_main R.hi.le ht hs).2
      rcases safety with h'|h'
      · rw [ht',hs',Row.step_down,Row.step_up] at h'
        linarith [le_abs_self (R.input t - R.input s)]
      linarith [le_abs_self (R.input t - R.input s)]
    · have le : R.input t ≤ R.input s := by
        by_contra! hl
        have hb : R.bit s = true := (C.rule_spec R.hi).mono hl.le ht'
        rw [hs'] at hb; contradiction
      rw [Row.step_down, Row.step_up] at h
      unfold Row.size at hd
      linarith
  rw [eq, add_sub_add_right_eq_sub] at h
  refine ⟨h, eq, ?_⟩
  cases hb : R.bit s
  · obtain ⟨y, _, _, _, hu⟩ := R.low_down ht h hb
    linarith [R.row.hu, cap_le C y]
  · obtain ⟨y, _, _, _, hu⟩ := R.high_up hs h (eq.trans hb)
    linarith [R.row.hv, cap_le C y]

theorem legal_inward (ht : Mesh t) (hs : Mesh s) {b : Bool}
    (h : R.row.size < |R.input s - R.input t|) (hin : Inward (R.input t) (R.input s) b) :
    R.row.Legal (R.input t) b := by
  have hs' := (R.mem hs).bounds
  unfold Row.size at h
  cases b
  · change R.input s ≤ R.input t at hin
    rw [abs_of_nonpos (sub_nonpos.mpr hin)] at h
    exact (Row.legal_down (R.mem ht)).mpr (by linarith [R.row.hv])
  · change R.input t ≤ R.input s at hin
    rw [abs_of_nonneg (sub_nonneg.mpr hin)] at h
    exact (Row.legal_up (R.mem ht)).mpr (by linarith [R.row.hu])

theorem can_inward (ht : Mesh t) (hs : Mesh s) {b : Bool}
    (h : C.kappa C.U_main t < |R.input s - R.input t| - R.row.size) (hin : Inward (R.input t) (R.input s) b) :
    C.Can C.U_main R.idx R.hi t (R.input t) b := by
  have hl := R.legal_inward ht hs (by linarith [(C.kappa_bounds ht.1 C.main_valid).1]) hin
  by_contra hn
  obtain ⟨_, hr, hg⟩ := C.violation R.hi C.main_valid (R.controlled ht) hl hn
  have hw := ((C.own t).mem _ R.hi.le).bounds
  have hw' := (R.mem hs).bounds
  change Nval - C.kappa C.U_main t < |R.input t - C.own t R.idx| + R.row.size at hg
  cases b
  · change R.input t < C.own t R.idx at hr
    change R.input s ≤ R.input t at hin
    rw [abs_of_neg (sub_neg.mpr hr)] at hg
    rw [abs_of_nonpos (sub_nonpos.mpr hin)] at h
    linarith
  · change C.own t R.idx < R.input t at hr
    change R.input t ≤ R.input s at hin
    rw [abs_of_pos (sub_pos.mpr hr)] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr hin)] at h
    linarith

private theorem cycle_tail {i : ℕ} {p z : ℝ} (hi : i ≤ C.n) (hs : Mesh s)
    (_ht : Mesh t) (ho : s*t ≤ 0) (hd : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2)
    (hm : |s| ≤ (Qval+2)/2)
    (hp : C.Prefix i s p) (hc : C.Controlled C.U_main i s p)
    (hz : C.Bridged i t z) :
    Qval - 4 < |z-p| := by
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs.1 C.main_valid hp hc
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with a|a
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs.1 hy.2 ce a
  have U := (C.inner_budget (by linarith : |s| ≤ Qval-10)).2
  rcases hs.1.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at hd
    rw [abs_of_pos (by linarith : 0<t+y)]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! a
      exact ho.not_gt (mul_pos_of_neg_of_neg neg a)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at hd
    rw [abs_of_neg (by linarith : t+y<0)]
    constructor <;> linarith

private theorem improve_inward (ht : Mesh t) (hs : Mesh s) (ho : t * s ≤ 0)
    (hd : Qval ≤ |t-s| ∧ |t-s| ≤ Qval+2) (hm : |t| ≤ (Qval + 2) / 2)
    (h : Qval - 2 - 8 < |R.input s - R.input t| - R.row.size) :
    Qval - 4 < |R.input s - R.input t| - R.row.size := by
  have hk : C.kappa C.U_main t < |R.input s - R.input t| - R.row.size := by
    have he : C.kappa C.U_main t ≤ |t| + 2 := (C.kappa_bounds ht.1 C.main_valid).2.2
    linarith
  obtain ⟨b, hb⟩ : ∃ b, Inward (R.input t) (R.input s) b := by
    rcases le_total (R.input t) (R.input s) with e | e
    · exact ⟨true, e⟩
    · exact ⟨false, e⟩
  have e := R.can_inward ht hs hk hb
  have he := cycle_tail R.hi ht hs ho hd hm
    (C.prefix_step R.hi (R.controlled ht).path e.1) e.2
    (C.bridge_step R.hi (R.controlled hs).path (!b))
  rw [bridge_distance _ hb] at he
  change Qval - 4 < |(|R.input s - R.input t| - R.row.size)| at he
  rw [abs_of_pos (by linarith)] at he
  linarith

theorem output_short (hs : Mesh s) (ht : Mesh t) (ha : Across s t) :
    |R.output s - R.output t| ≤ R.cut := by
  obtain ⟨ho, hm, hr⟩ := ha.spec
  have h := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho.le
  rw [abs_sub_comm (R.input t)] at h
  change rho (s - t) - (6 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  by_contra! hn
  have e : R.cut < |R.input s - R.input t| ∧
      |R.input s - R.input t| - R.row.size < C.U_main := by
    rcases lt_abs.mp hn with hn | hn
    · obtain ⟨a, _, b⟩ := R.retained hs ht hn (.inr (by linarith))
      rw [abs_of_pos (lt_trans (by linarith [R.cut_info.1] : 0<R.cut) a)]; exact ⟨a, b⟩
    · obtain ⟨a, _, b⟩ := R.retained ht hs (by linarith) (.inr (by rw [rho_sub_comm];linarith))
      rw [abs_sub_comm, abs_of_pos (lt_trans (by linarith [R.cut_info.1] : 0<R.cut) a)]; exact ⟨a, b⟩
  rw [abs_of_pos (by linarith [R.cut_info.2.1])] at h
  have hc : C.U_main ≤ Qval - 4 := min_le_left _ _
  rcases le_total |s| |t| with l | l
  · have h' := R.improve_inward hs ht ho.le ⟨ha.dist.1, by linarith [ha.dist.2]⟩
      (by rcases hm with hm | hm <;> linarith)
      (by rw [abs_sub_comm]; linarith)
    rw [abs_sub_comm] at h'
    linarith
  · have h' := R.improve_inward ht hs (by rw [mul_comm]; exact ho.le)
      (by rw [abs_sub_comm]; exact ⟨ha.dist.1, by linarith [ha.dist.2]⟩)
      (by rcases hm with hm | hm <;> linarith) (by linarith)
    linarith

private theorem force_far (ht : Mesh t) (hs : Mesh s) (ht' : |t| = 2)
    (hk : qval - 8 < C.kappa C.U_main s) : 8 ≤ |R.input t - R.input s| := by
  have hm := (C.kappa_bounds hs.1 C.main_valid).2.2
  have hj : rho (t - s) - 8 < |R.input t - R.input s| := (C.fixed_main R.hi.le ht hs).1
  rw [rho_eq_abs (by linarith [abs_sub t s, hs.1.2])] at hj
  have hb := abs_sub_abs_le_abs_sub s t
  rw [abs_sub_comm] at hb
  linarith

private theorem large_inward (ht : Mesh t) (hs : Mesh s) (hm : |s| ≤ |t|)
    (hd : |t - s| = qval) (hb : Inward (R.input t) (R.input s) (R.bit t))
    (hl : R.row.size < |R.input s - R.input t|) :
    qval - 8 < |R.input s - R.input t| - R.row.size := by
  have h := C.larger_inward_bridge R.hi C.main_valid (R.controlled hs) (R.controlled ht)
    (C.main_budget ht.1) hb (R.can ht) hm
  change rho (t - s) - (6 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  rw [abs_of_pos (sub_pos.mpr hl), rho_eq_abs (by linarith), hd] at h
  linarith

theorem inward_outer (ht : Mesh t) (hs : Mesh s) (hd : |t - s| = qval)
    (hb : Inward (R.input t) (R.input s) (R.bit t))
    (hl : R.row.size < |R.input s - R.input t|)
    (hu : |R.input s - R.input t| - R.row.size < C.U_main) : C.EndsOuter t := by
  rcases tracked_alt (C := C) ht with hc | ho
  · have hsuf : C.Suffix (R.idx + 1) (R.input t + R.row.step (R.bit t)) (C.height C.n t) := by
      rw [← R.step]; exact C.fixed_suffix R.hi ht
    have h := C.central_bridge_q R.hi (R.controlled hs).path hb hsuf hc hd
    change qval - 2 * C.r < |(|R.input s - R.input t| - R.row.size)| at h
    rw [abs_of_pos (sub_pos.mpr hl)] at h
    linarith [show C.U_main ≤ qval - 2 * C.r from min_le_right _ _]
  · exact ho

theorem long_exception (ht : Mesh t) (hs : Mesh s)
    (hm : (|t| = 2 ∧ |s| = Qval - 2) ∨ (|t| = Qval - 2 ∧ |s| = 2))
    (hd : |t - s| = qval) (h : R.cut < R.output t - R.output s) :
    (R.bit t = true ∧ R.bit s = true ∧ 0 < R.input t ∧ |t| = Qval - 2 ∧ C.EndsOuter s) ∨
    (R.bit t = false ∧ R.bit s = false ∧ R.input s < 0 ∧ |s| = Qval - 2 ∧ C.EndsOuter t) := by
  obtain ⟨hl, he, hu⟩ := R.retained ht hs h (.inr (by rw [rho_eq_abs (by linarith),hd];norm_num [qval]))
  have h₀ := R.cut_info.2.1.trans_lt hl
  have e := lt_trans (by linarith [R.cut_info.1] : 0<R.cut) hl
  have e' : R.input s < R.input t := by linarith
  have h₁ := (R.mem ht).bounds.2
  have h₂ := (R.mem hs).bounds.1
  have hc : C.U_main ≤ Qval - 4 := min_le_left _ _
  have hs' : R.input s < 0 := by linarith [R.cut_info.1]
  have ht' : 0 < R.input t := by linarith [R.cut_info.1]
  cases hb : R.bit s
  · right
    have ha := he.trans hb
    rcases hm with hm | hm
    · refine ⟨ha, rfl, hs', hm.2, R.inward_outer ht hs hd (by rw [ha]; exact e'.le) ?_ ?_⟩ <;>
        rw [abs_sub_comm, abs_of_pos e] <;> assumption
    · have hq := R.large_inward ht hs (by linarith) hd (by rw [ha]; exact e'.le)
        (by rw [abs_sub_comm, abs_of_pos e]; exact h₀)
      rw [abs_sub_comm, abs_of_pos e] at hq
      obtain ⟨y, hy, hy', hy₁, hy₂⟩ := R.low_down ht hl hb
      have hd' := R.force_far hs hy hm.2 (by linarith [R.row.hu])
      rw [abs_of_nonneg (sub_nonneg.mpr hy')] at hd'
      unfold Row.size at hq
      linarith [R.row.hu, cap_le C y]
  · left
    have ha := he.trans hb
    have hds : |s - t| = qval := (abs_sub_comm _ _).trans hd
    rcases hm with hm | hm
    · have hq := R.large_inward hs ht (by linarith) hds (by rw [hb]; exact e'.le)
        (by rw [abs_of_pos e]; exact h₀)
      rw [abs_of_pos e] at hq
      obtain ⟨y, hy, hy', hy₁, hy₂⟩ := R.high_up hs hl ha
      have hd' := R.force_far ht hy hm.1 (by linarith [R.row.hv])
      rw [abs_of_nonpos (sub_nonpos.mpr hy')] at hd'
      unfold Row.size at hq
      linarith [R.row.hv, cap_le C y]
    · refine ⟨ha, rfl, ht', hm.1, R.inward_outer hs ht hds (by rw [hb]; exact e'.le) ?_ ?_⟩ <;>
        rw [abs_of_pos e] <;> assumption
end RowMark

def small (pos : Bool) : ℝ := if pos then 2 else -2
def large (pos : Bool) : ℝ := if pos then Qval - 2 else -Qval + 2

theorem small_mesh (pos : Bool) : Mesh (small pos) := by
  cases pos
  · change Mesh (-2)
    exact odd_exception.2.2.2 ▸ (show Mesh (negCycle (cycNext 0)) from odd_mesh false _)
  · exact Half.left.mesh

theorem large_mesh (pos : Bool) : Mesh (large pos) := by
  cases pos
  · change Mesh (-Qval + 2)
    exact odd_exception.2.2.1 ▸ (show Mesh (negCycle 0) from odd_mesh false _)
  · exact Half.right.mesh

theorem exc_dist (pos : Bool) : |small pos - large pos| = qval := by
  cases pos <;> norm_num [small, large, Qval, qval]

theorem exc_rho (pos : Bool) : rho (small pos - large pos) = qval := by
  rw [rho_eq_abs (by rw [exc_dist]; norm_num [Qval, qval]), exc_dist]

theorem exc_J {X : ℝ → ℝ} {w : ℝ} (pos : Bool)
    (h : ∀ s t, Mesh s → Mesh t → Across s t → |X s - X t| ≤ w) :
    J w X pos = if pos then longDelta w (X (small pos)) (X (large pos))
      else longDelta w (X (large pos)) (X (small pos)) := by
  rw [J_exception _ _ _ h]
  obtain ⟨a, b, c, d⟩ := odd_exception
  unfold posCycle at a b
  unfold negCycle at c d
  cases pos <;> simp [a, b, c, d, small, large]

namespace BlockContext
variable (B : C.BlockContext)

theorem ent_short (pos : Bool) (s t : ℝ) (hs : Mesh s) (ht : Mesh t) (ha : Across s t) :
    |B.ent s - B.ent t| ≤ B.entMark.gate pos := by
  unfold ent entVertex
  rcases B.entrance with h | ⟨i, hi, hm, h⟩
  · rw [h]
    change |C.height 0 s - C.height 0 t| ≤ Hval
    rw [C.height_start hs, C.height_start ht, add_sub_add_left_eq_sub]
    exact hs.1.dist ht.1
  · rw [h]
    let R := RowMark.mk (C:=C) i hi hm
    exact (R.output_short hs ht ha).trans (R.cut_gate pos)

theorem Jent_le (pos : Bool) : B.Jent pos ≤ 1 := by
  rw [Jent, J_exception _ _ _ (B.ent_short pos)]
  unfold longDelta
  split_ifs <;> norm_num

theorem ent_inc (pos : Bool) (h : B.Jent pos = 1) :
    C.EndsOuter (small pos) ∧ ∃ R : C.RowMark, B.entMark = .row R.idx R.hi R.marked ∧
      R.bit (large pos) = pos ∧ (if pos then 0 < R.input (large pos) else R.input (large pos) < 0) := by
  rcases B.entrance with e | ⟨i, hi, hm, e⟩
  · unfold Jent ent entVertex at h
    rw [e] at h
    change J Hval (C.height 0) pos = 1 at h
    rw [Mark.init_J] at h; norm_num at h
  let R : C.RowMark := ⟨i, hi, hm⟩
  rw [Jent, exc_J _ (B.ent_short pos)] at h
  unfold ent entVertex at h
  rw [e] at h
  cases pos
  · change longDelta (R.gate false) (R.output (large false)) (R.output (small false)) = 1 at h
    have he : R.gate false < R.output (small false) - R.output (large false) := by
      unfold longDelta at h; split_ifs at h <;> first | assumption | norm_num at h
    rcases R.long_exception (small_mesh false) (large_mesh false)
        (by left; norm_num [small, large, Qval]) (exc_dist false) (lt_of_le_of_lt (R.cut_gate false) he) with h' | h'
    · norm_num [small, Qval] at h'
    · exact ⟨h'.2.2.2.2, R, e, h'.2.1, h'.2.2.1⟩
  · change longDelta (R.gate true) (R.output (small true)) (R.output (large true)) = 1 at h
    have he : R.gate true < R.output (large true) - R.output (small true) := by
      unfold longDelta at h; split_ifs at h <;> first | assumption | norm_num at h
    rcases R.long_exception (large_mesh true) (small_mesh true)
        (by right; norm_num [small, large, Qval]) ((abs_sub_comm _ _).trans (exc_dist true)) (lt_of_le_of_lt (R.cut_gate true) he)
        with h' | h'
    · exact ⟨h'.2.2.2.2, R, e, h'.1, h'.2.2.1⟩
    · norm_num [small, Qval] at h'

theorem not_both_increase : ¬ (B.Jent true = 1 ∧ B.Jent false = 1) := by
  rintro ⟨hp, hn⟩
  obtain ⟨_, ⟨i, hi, hm⟩, he, hb, hh⟩ := B.ent_inc true hp
  obtain ⟨_, ⟨j, hj, hj'⟩, he', hb', hh'⟩ := B.ent_inc false hn
  have e : i = j := Mark.row.inj (he.symm.trans he')
  subst j
  let R : C.RowMark := ⟨i, hi, hm⟩
  change 0 < R.input (large true) at hh
  change R.input (large false) < 0 at hh'
  have h : R.bit (large false) = true := (C.rule_spec hi).mono (hh'.trans hh).le hb
  exact Bool.noConfusion (hb'.symm.trans h)
end BlockContext


def face (pos : Bool) (x : ℝ) := if pos then -x else x

theorem face_add (pos : Bool) (x y : ℝ) : face pos (x + y) = face pos x + face pos y := by
  cases pos <;> simp [face, add_comm]

theorem face_sub (pos : Bool) (x y : ℝ) : face pos (x - y) = face pos x - face pos y := by
  cases pos <;> simp [face, sub_eq_add_neg, add_comm]

theorem face_abs (pos : Bool) (x : ℝ) : |face pos x| = |x| := by cases pos <;> simp [face]

theorem face_abs_sub (pos : Bool) (x y : ℝ) :
    |face pos x - face pos y| = |x - y| := by rw [← face_sub, face_abs]

theorem face_large (pos : Bool) : face pos (large pos) = -Qval + 2 := by
  cases pos <;> norm_num [face, large, Qval]

theorem face_small (pos : Bool) : face pos (small pos) = -2 := by cases pos <;> simp [face, small]
theorem face_other (pos : Bool) : face pos (small (!pos)) = 2 := by cases pos <;> simp [face, small]

theorem face_step (pos : Bool) (a : Row) :
    face pos (a.step (!pos)) - face pos (a.step pos) = a.size := by
  cases pos <;> simp [face, Row.size]
  ring

theorem face_strip {p : ℝ} (pos : Bool) (h : InStrip p) : InStrip (face pos p) := by
  rw [InStrip, face_abs]; exact h

theorem recover_with_cap {i : ℕ} {p U : ℝ} (hU : ValidCap U) (hi : i ≤ C.n) (ht : Label t) (hp : C.Prefix i t p)
    (side : if 0 < t then p ≤ C.own t i else C.own t i ≤ p) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled U C.n t Y := by
  have hk : C.kappa U t ≤ Qval - 2 :=
    (min_le_right _ _).trans hU.2
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    apply C.controlled_continuation le_rfl ht hU hp
    have ha : C.A t < 4 := by linarith [(C.A_bounds t).2, C.f_lt]
    rw [Controlled, gap, abs_le]
    unfold A at ha
    unfold own at side ⊢
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] at side ha ⊢ <;>
      constructor <;> linarith [hp.2.bounds]
  | of_succ i hi ih =>
    by_cases hc : C.Controlled U i t p
    · exact C.controlled_continuation hi.le ht hU hp hc
    have hg : Nval - C.kappa U t < |p - C.own t i| := lt_of_not_ge hc
    obtain ⟨b, hb, _, _⟩ := C.follow_step (t := t) (K := 0) hi hp.2
      (by change 0 < |p - _|; linarith)
      (by rw [sub_zero]; exact strip_distance hp.2 ((C.own t).mem _ hi.le))
    have hpre := C.prefix_step hi hp hb
    suffices ∃ Y, C.Suffix (i+1) (p + C.body[i].step b) Y ∧ C.Controlled U C.n t Y by
      obtain ⟨Y, hs, hY⟩ := this
      refine ⟨Y, ?_, hY⟩
      unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      exact .cons hp.2 b hs
    by_cases hn : C.Controlled U (i+1) t (p + C.body[i].step b)
    · exact C.controlled_continuation hi ht hU hpre hn
    apply ih hpre
    have hd := (C.size_bounds i hi).2
    have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧
        C.body[i].step c ≤ C.body[i].v := by
      cases c <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [C.body[i].hu, C.body[i].hv]
    have h₁ := bounds b
    have h₂ := bounds (C.refBit t i hi)
    unfold Row.size at hd
    rw [Controlled, gap, C.ref_step t hi, abs_le] at hn
    rw [C.ref_step t hi]
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
      rcases lt_abs.mp hg with hg | hg <;> by_contra! hrev <;>
      apply hn <;> constructor <;> linarith

namespace RowMark
variable (R : C.RowMark)

theorem wide_width (hd : Hval + 8 < R.row.size) : W R.row = R.row.size := by
  unfold W k tau; rw [abs_of_pos (by linarith)]; ring

theorem d_upper : R.row.size ≤ Hval + Tval := by
  have h := R.k_le
  unfold k tau at h
  linarith [(abs_le.mp h).2]

private theorem tight_opposite (hs : Mesh s) (ht : Mesh t)
    (ho : s * t ≤ 0) (hl : |s| ≤ (Qval + 2) / 2) :
    |R.input s - R.input t| < Nval - rho (s - t) + 4 := by
  have h := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf t) (indexOf s)
  rw [index_val hs, index_val ht] at h
  have h' := (h (C.inner_budget (by linarith)) (opposite_direction ho)).2
  rw [abs_sub_comm]
  exact h'.trans_le (by norm_num)

theorem exit_opposite (hd : Hval + 16 < R.row.size)
    (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0)
    (hm : |s| + |t| ≤ Qval + 2) (hr : Qval - 2 ≤ rho (s - t)) :
    |R.input s - R.input t| < R.row.size - rho (s - t) + 8 := by
  have h := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho
  rw [abs_sub_comm (R.input t)] at h
  change rho (s - t) - (6 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  have hu : |R.input s - R.input t| < Nval - rho (s - t) + 4 := by
    rcases le_total |s| |t| with e | e
    · exact R.tight_opposite hs ht ho (by linarith)
    · rw [abs_sub_comm, rho_sub_comm]
      exact R.tight_opposite ht hs (by rw [mul_comm]; exact ho) (by linarith)
  rcases lt_abs.mp h with h | h <;> linarith

theorem exit_across (hd : Hval + 16 < R.row.size) (hs : Mesh s) (ht : Mesh t)
    (ha : Across s t) : |R.input s - R.input t| < R.row.size - rho (s - t) + 8 := by
  obtain ⟨ho, hm, hr⟩ := ha.spec
  exact R.exit_opposite hd hs ht ho.le (by rcases hm with hm | hm <;> linarith) (by linarith)

theorem anti_exit (hd : Hval + 16 < R.row.size) (pos : Bool) :
    Qval - 4 < |R.input (small pos) - R.input (large (!pos))| ∧
    |R.input (small pos) - R.input (large (!pos))| < R.row.size - Qval + 8 := by
  have ho : small pos * large (!pos) ≤ 0 := by cases pos <;> norm_num [small, large, Qval]
  have hr : rho (small pos - large (!pos)) = Qval := by
    cases pos <;> rw [rho_eq_abs (by norm_num [small, large, Qval])] <;> norm_num [small, large, Qval]
  have h := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf (large (!pos)))
    (indexOf (small pos))
  rw [index_val (large_mesh _), index_val (small_mesh _)] at h
  have h' := (h (C.inner_budget (by cases pos <;> norm_num [small, Qval]))
    (opposite_direction ho)).1
  rw [hr] at h'
  constructor
  · rw [abs_sub_comm]
    apply lt_of_le_of_lt _ h'
    norm_num
  · rw [← hr]
    exact R.exit_opposite (by linarith [C.f_pos]) (small_mesh _) (large_mesh _) ho
      (by cases pos <;> norm_num [small, large, Qval]) (by linarith)

def excGap (pos : Bool) :=
  face pos (R.input (large pos)) - face pos (R.input (small pos))

theorem abs_excGap (pos : Bool) :
    |R.excGap pos| = |R.input (small pos) - R.input (large pos)| := by
  rw [excGap, face_abs_sub, abs_sub_comm]

theorem exit_recovery (hd : Hval + 16 < R.row.size) (pos : Bool)
    (hl : R.row.size < R.excGap pos) {B : ℝ} (hb : 2 ≤ B) (ha : C.A (large pos) ≤ B) :
    ∃ Y, C.Suffix R.idx (R.input (large pos)) Y ∧ Accurate (large pos) Y B := by
  have ht := (large_mesh pos).1
  have hp := (R.controlled (large_mesh pos)).path
  have budget : C.Budget U_short (large pos) B := by
    rw [Budget,kappa,sub_le_comm,le_min_iff]
    unfold U_short
    refine ⟨?_,?_,?_⟩ <;>linarith [C.f_lt,C.f_pos,C.A_bounds (large pos),ht.2]
  by_cases hc : C.Controlled U_short R.idx (large pos) (R.input (large pos))
  · exact C.accurate_suffix R.hi.le ht short_valid hp hc budget
  have hs : 0 < face pos (R.input (large pos)) := by
    have h₀ := (face_strip pos (R.mem (small_mesh pos))).bounds
    unfold excGap at hl
    linarith [C.f_pos]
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
  have hB := budget
  exact ⟨Y, hy, C.accurate_end ht (by simpa using hp.append hy) hY hB.1 hB.2⟩

theorem retrospective_upper (hd : Hval + 16 < R.row.size) (pos : Bool)
    (hl : R.row.size < R.excGap pos) {B : ℝ} (hb : 2 ≤ B) (ha : C.A (large pos) ≤ B) :
    |R.input (small pos) - R.input (large pos)| < Nval - qval + (B+2) := by
  obtain ⟨Y, hy, hY⟩ := R.exit_recovery hd pos hl hb ha
  have prev (j : ℕ) (hj : j ≤ R.idx) : C.Suffix j (C.height j (large pos)) Y := by
    induction hj using Nat.decreasingInduction with
    | self => exact hy
    | of_succ j hj ih =>
      have hj' : j < C.n := hj.trans R.hi
      unfold Suffix
      rw [List.drop_eq_getElem_cons hj']
      exact Run.cons (C.track hj'.le (large_mesh pos)).path.2 _
        (by rw [← C.height_step hj']; exact ih)
  have ht := (large_mesh pos).1
  have hs := (small_mesh pos).1
  have dist := ht.dist hs
  have hd' := ht.direction (by cases pos <;> norm_num [large, small, Qval] :
      |small pos| ≤ |large pos|)
  have lower (j : ℕ) (hj : j < R.idx) :
      rho (large pos - small pos) - (B+2) <
      |C.height j (small pos) - C.height j (large pos)| := by
    have h := C.suffix_test ht dist hd'
      (C.track (hj.trans R.hi).le (small_mesh pos)).path.bridge (prev j hj.le) hY
    linarith
  have h := C.joint_upper (P := fun j => C.height j (small pos))
    (Q := fun j => C.height j (large pos)) (L := B+2) R.hi.le dist (by linarith [C.f_pos])
    (C.height_start (small_mesh pos)) (C.height_start (large_mesh pos)) lower
    (fun j _ hj => ⟨C.rule j hj, (C.rule_spec hj).mono, C.height_step hj _, C.height_step hj _⟩)
  rw [rho_sub_comm, exc_rho] at h
  exact h

theorem exit_exception (hd : Hval + 16 < R.row.size) (pos : Bool) (hl : R.row.size < R.excGap pos) :
    qval - 2 * tau R.row - 17 < |R.excGap pos| - R.row.size ∧
    |R.excGap pos| - R.row.size < Nval - qval + (4+C.f) - R.row.size ∧
    Nval - qval + (4+C.f) - R.row.size < qval - 2*C.r := by
  have hp := R.projected_lower (small_mesh pos) (large_mesh pos)
  have hu := R.retrospective_upper hd pos hl (B:=2+C.f)
    (by linarith [C.f_pos]) (by linarith [C.f_lt,C.A_bounds (large pos)])
  have hlt := hl.trans_le (le_abs_self _)
  rw [R.abs_excGap] at hlt ⊢
  rw [exc_rho, k, abs_of_pos (by unfold tau; linarith [C.f_pos] : 0 < tau R.row)] at hp
  refine ⟨?_, by linarith, by linarith [C.f_add_r,C.f_pos]⟩
  rcases proj_cases R.row (R.mem (small_mesh pos)) (R.mem (large_mesh pos)) with ⟨_, e⟩ | e
  · rw [R.wide_width (by linarith [C.f_pos])] at e; linarith
  · unfold x at hp
    rw [e, abs_of_pos (sub_pos.mpr hlt)] at hp
    linarith

theorem small_outer (hd : Hval + 16 < R.row.size) {pos b : Bool} {y : ℝ}
    (hl : R.row.size < R.excGap pos)
    (hin : Inward (R.input (small pos)) (R.input (large pos)) b)
    (hy : C.Suffix (R.idx + 1) (R.input (small pos) + R.row.step b) y) :
    C.Outer (small pos) y := by
  have hp := C.prefix_step R.hi (R.controlled (small_mesh pos)).path
    (show R.row.Legal (R.input (small pos)) b from hy.start)
  rcases C.endpoint_alternative (by simpa using hp.append hy :
      Strip C.body (C.w + small pos) y) with hc | ho
  · have h := C.central_bridge_q R.hi (R.controlled (large_mesh pos)).path hin hy hc
      (exc_dist pos)
    change qval - 2*C.r <
      |(|R.input (large pos) - R.input (small pos)| - R.row.size)| at h
    rw [abs_sub_comm (R.input (large pos)), ← R.abs_excGap,
      abs_of_pos (sub_pos.mpr (hl.trans_le (le_abs_self _)))] at h
    linarith [(R.exit_exception hd pos hl).2,C.f_pos]
  · exact ho

theorem large_in (pos : Bool) (hl : R.row.size < R.excGap pos) :
    Inward (R.input (large pos)) (R.input (small pos)) pos := by
  have hn := R.row.size_nonneg
  cases pos <;> simp only [excGap, face, Inward, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;>
    linarith

theorem small_in (pos : Bool) (hl : R.row.size < R.excGap pos) :
    Inward (R.input (small pos)) (R.input (large pos)) (!pos) := by
  cases pos <;> exact R.large_in _ hl

theorem large_legal (pos : Bool) (hl : R.row.size < R.excGap pos) :
    R.row.Legal (R.input (large pos)) pos := by
  apply R.legal_inward (large_mesh pos) (small_mesh pos) _ (R.large_in pos hl)
  rw [← R.abs_excGap]
  exact hl.trans_le (le_abs_self _)

theorem small_legal (pos : Bool) (hl : R.row.size < R.excGap pos) :
    R.row.Legal (R.input (small pos)) (!pos) := by
  apply R.legal_inward (small_mesh pos) (large_mesh pos) _ (R.small_in pos hl)
  rw [abs_sub_comm, ← R.abs_excGap]
  exact hl.trans_le (le_abs_self _)
end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

theorem Jexit_formula (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 16 < R.row.size) (pos : Bool) :
    B.Jexit pos = if R.row.size < -R.excGap pos then 1
      else if R.row.size < R.excGap pos then -1 else 0 := by
  unfold Jexit exitHeight exitVertex
  rw [he]
  change J (R.gate pos) R.input pos = _
  have hn := B.exit_neg
  rw [he] at hn
  rw [R.wide_gate hn (by linarith)]
  rw [R.wide_width (by linarith), exc_J]
  · cases pos <;> simp only [longDelta, RowMark.excGap, face, Bool.false_eq_true,
      ite_true, ite_false, neg_sub_neg, neg_sub]
  · intro s t hs ht ha
    have h := R.exit_across hd hs ht ha
    have d := ha.spec.2.2
    linarith

end BlockContext

namespace RowMark
variable (R : C.RowMark)

private theorem short_tracked {s a : ℝ} (hs : Mesh s) (ha : Mesh a) (hs2 : |s| = 2)
    (wide : 114 < R.row.size)
    (smallpart : (Hval-10 < R.x s ∧ R.x s=R.input s+ -R.row.u) ∨
      (R.x s < -Hval+10 ∧ R.x s=R.input s+R.row.v)) :
    |R.x s-R.output a| < Nval-8 := by
  have K : R.row.size ≤ Hval+42 := by
    rw [← R.wide_width (by linarith),W];linarith [R.k_le]
  have low := (R.mem ha).bounds
  have high := (R.mem hs).bounds
  have b := (R.prefix_x hs).2.bounds
  have b' : -Hval ≤ R.output a ∧ R.output a ≤ Hval :=
    (C.track R.hi ha).path.2.bounds
  have cut : R.cut ≤ Hval+42 := R.cut_info.2.2.2.trans (by unfold W;linarith [R.k_le])
  have far_bound (y : ℝ) (hy : Mesh y) (hy35 : 35 < |y|) : |R.input s - R.input y| < 155 := by
    have hd := (C.fixed_main R.hi.le hs hy).2
    have hsy_lo : 33 < |s - y| := by
      have h1 := abs_sub_abs_le_abs_sub y s
      rw [abs_sub_comm] at h1
      linarith
    have hsy_hi : |s - y| ≤ Qval := by linarith [abs_sub s y, hy.1.2]
    rw [rho_eq_abs hsy_hi] at hd
    linarith
  by_contra! bad
  rw [R.step] at b' bad
  rcases smallpart with ⟨top,u⟩|⟨bot,v⟩
  · have bit : R.bit a = false := by
      by_contra! f
      rw [Bool.eq_true_of_not_eq_false f,Row.step_up] at bad b'
      unfold Row.size at wide
      rcases le_abs.mp bad with l|l <;>linarith
    rw [bit, Row.step_down] at bad b'
    have g : R.cut < R.input s-R.input a := by
      rcases le_abs.mp bad with l|l <;>linarith
    obtain ⟨y,hy,hle,_,hy'⟩ := R.low_down hs g bit
    rcases le_or_gt |y| 35 with hy35 | hy35
    · have hk : C.kappa C.U_main y ≤ 37 := by
        linarith [(C.kappa_bounds hy.1 C.main_valid).2.2]
      rcases le_abs.mp bad with l|l <;>linarith [R.row.hu]
    · have hf := abs_lt.mp (far_bound y hy hy35)
      rcases le_abs.mp bad with l|l <;>linarith
  · have bit : R.bit a = true := by
      by_contra! f
      rw [Bool.eq_false_iff.mpr f,Row.step_down] at bad b'
      unfold Row.size at wide
      rcases le_abs.mp bad with l|l <;>linarith
    rw [bit,Row.step_up] at bad b'
    have g : R.cut < R.input a-R.input s := by
      rcases le_abs.mp bad with l|l <;>linarith
    obtain ⟨y,hy,hle,_,hy'⟩ := R.high_up hs g bit
    rcases le_or_gt |y| 35 with hy35 | hy35
    · have hk : C.kappa C.U_main y ≤ 37 := by
        linarith [(C.kappa_bounds hy.1 C.main_valid).2.2]
      rcases le_abs.mp bad with l|l <;>linarith [R.row.hv]
    · have hf := abs_lt.mp (far_bound y hy hy35)
      rcases le_abs.mp bad with l|l <;>linarith

private theorem cycle_tail8 {i : ℕ} {p z : ℝ} (hi : i ≤ C.n) (hs : Mesh s)
    (_ht : Mesh t) (ho : s*t ≤ 0) (hd : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2)
    (hm : |s| ≤ (Qval+2)/2)
    (hp : C.Prefix i s p) (hc : C.Controlled C.U_main i s p)
    (hz : C.Bridged i t z) :
    Qval - 4 < |z-p| := by
  obtain ⟨y,hy,ce⟩ := C.controlled_continuation hi hs.1 C.main_valid hp hc
  have whole : Strip C.body (C.w+s) y := by simpa using hp.append hy
  have h := C.splice hz hy
  have p₂ := C.f_add_r
  have p₃ := C.f_lt
  have p₄ := C.r_lt
  apply lt_of_le_of_lt _ h
  rw [C.phi_eq_min, le_min_iff]
  rcases C.endpoint_alternative whole with a|a
  · have b := abs_le.mp (abs_abs_sub_abs_le (t+y) (t-s))
    rw [show t+y-(t-s) = s+y by ring, abs_sub_comm t s] at b
    constructor <;> linarith
  have b := C.outer_accuracy hs.1 hy.2 ce a
  have U := (C.inner_budget (by linarith : |s| ≤ Qval-10)).2
  rcases hs.1.cases with g|g
  · have pos : 0 < s := by linarith
    have neg : t ≤ 0 := nonpos_of_mul_nonpos_right ho pos
    simp only [sgn, ite_eq_left pos, one_mul] at b
    rw [abs_of_pos (by linarith : 0<s-t)] at hd
    rw [abs_of_pos (by linarith : 0<t+y)]
    constructor <;> linarith
  · have neg : s < 0 := by linarith
    have pos : 0 ≤ t := by
      by_contra! a
      exact ho.not_gt (mul_pos_of_neg_of_neg neg a)
    simp only [sgn, ite_eq_right neg.not_gt, ite_eq_left neg, neg_one_mul] at b
    rw [abs_of_neg (by linarith : s-t < 0)] at hd
    rw [abs_of_neg (by linarith : t+y<0)]
    constructor <;> linarith

private theorem improve_inward8 (ht : Mesh t) (hs : Mesh s) (ho : t * s ≤ 0)
    (hd : Qval ≤ |t-s| ∧ |t-s| ≤ Qval+2) (hm : |t| ≤ (Qval + 2) / 2)
    (h : Qval - 2 - 8 < |R.input s - R.input t| - R.row.size) :
    Qval - 4 < |R.input s - R.input t| - R.row.size := by
  have hk : C.kappa C.U_main t < |R.input s - R.input t| - R.row.size := by
    have he : C.kappa C.U_main t ≤ |t| + 2 := (C.kappa_bounds ht.1 C.main_valid).2.2
    linarith
  obtain ⟨b, hb⟩ : ∃ b, Inward (R.input t) (R.input s) b := by
    rcases le_total (R.input t) (R.input s) with e | e
    · exact ⟨true, e⟩
    · exact ⟨false, e⟩
  have e := R.can_inward ht hs hk hb
  have he := cycle_tail8 R.hi ht hs ho hd hm
    (C.prefix_step R.hi (R.controlled ht).path e.1) e.2
    (C.bridge_step R.hi (R.controlled hs).path (!b))
  rw [bridge_distance _ hb] at he
  change Qval - 4 < |(|R.input s - R.input t| - R.row.size)| at he
  rw [abs_of_pos (by linarith)] at he
  linarith

theorem history8 (hs : Mesh s) (ht : Mesh t) (ho : s*t ≤ 0)
    (hd : Qval ≤ |s-t| ∧ |s-t| ≤ Qval+2) (hm : |s| ≤ (Qval+2)/2) :
    |R.input s-R.input t| < Nval-Qval+4 := by
  let L := rho (t-s) - Qval + 4
  have low : 0 ≤ L := by
    unfold L
    rw [rho_sub_comm,rho_eq_min (hs.1.dist ht.1)]
    have h : Qval-2 ≤ min |s-t| (Hval-|s-t|) := le_min (by linarith) (by linarith)
    linarith
  have prev (j : ℕ) (hj : j < R.idx) : rho (t-s)-L < |C.height j s-C.height j t| := by
    have e := (hj.trans R.hi).le
    have g := cycle_tail8 e hs ht ho hd hm (C.track e hs).path
      (C.track e hs).control (C.track e ht).path.bridge
    rw [abs_sub_comm]
    unfold L
    linarith
  have h := C.joint_upper (P:=fun j => C.height j s) (Q:=fun j => C.height j t)
    (L:=L) R.hi.le (ht.1.dist hs.1) low (C.height_start hs) (C.height_start ht) prev
    (fun j _ hj => ⟨C.rule j hj, (C.rule_spec hj).mono, C.height_step hj _, C.height_step hj _⟩)
  unfold L at h
  change |C.height R.idx s-C.height R.idx t| < _
  linarith

theorem short8 (hd : Hval+8 < R.row.size)
    (hs : Mesh s) (ht : Mesh t) (ha : Across s t) :
    |R.input s - R.input t| ≤ R.row.size := by
  obtain ⟨ho, hm, hr⟩ := ha.spec
  have h := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho.le
  rw [abs_sub_comm (R.input t)] at h
  change rho (s-t)-(6+2) < |(|R.input s-R.input t|-R.row.size)| at h
  by_contra! large
  rw [abs_of_pos (sub_pos.mpr large)] at h
  rcases le_total |s| |t| with l|l
  · have low : |s| ≤ (Qval+2)/2 := by rcases hm with hm|hm <;>linarith
    have hdist : Qval ≤ |s - t| ∧ |s - t| ≤ Qval + 2 := ⟨ha.dist.1, by linarith [ha.dist.2]⟩
    have p := R.history8 hs ht ho.le hdist low
    have q := R.improve_inward8 hs ht ho.le hdist low (by rw [abs_sub_comm];linarith)
    rw [abs_sub_comm] at q
    linarith
  have low : |t| ≤ (Qval+2)/2 := by rcases hm with hm|hm <;>linarith
  have hdist : Qval ≤ |t - s| ∧ |t - s| ≤ Qval + 2 := by
    rw [abs_sub_comm]; exact ⟨ha.dist.1, by linarith [ha.dist.2]⟩
  have p := R.history8 ht hs (by rw [mul_comm];exact ho.le) hdist low
  have q := R.improve_inward8 ht hs (by rw [mul_comm];exact ho.le) hdist low (by linarith)
  rw [abs_sub_comm] at p
  linarith

theorem width8 (hd : Hval+8 < R.row.size) : W R.row = R.row.size := by
  unfold W k tau; rw [abs_of_pos (by linarith)]; ring

theorem overlap_descents (post pos : Bool) {v δ : ℝ}
    (ov : R.Overlap (RowMark.beginTag pos) (RowMark.endTag pos) v)
    (hshift : v - W R.row =
      R.inc pos 2 (Qval - 2) + (if R.markSign = 1 then 0 else W R.row) + (δ - 1) * W R.row)
    (hshort : ∀ s t, Mesh s → Mesh t → Across s t →
      |(Mark.row R.idx R.hi R.marked).actual post s - (Mark.row R.idx R.hi R.marked).actual post t| ≤ W R.row) :
    descents ((Mark.row R.idx R.hi R.marked).actual post) pos = ((M : ℝ) - R.markSign) / 2 + δ := by
  let m : C.Mark := .row R.idx R.hi R.marked
  obtain ⟨c, _, h⟩ := m.vertex_errors post
  have err (i : OddIdx) := h _ (odd_mesh pos i)
  choose E hE hmod _ using err
  let X (i : OddIdx) := m.actual post (oddCycle pos i)
  have hw : 0 < W R.row := by linarith [ov.wide]
  have hEeq (i : OddIdx) : E i = c := by
    have hi := hE i
    change |E i - c| ≤ R.radius at hi
    rw [ov.zero] at hi
    linarith [abs_nonpos_iff.mp hi]
  have edge (i : OddIdx) :
      X (cycNext i) - X i =
        m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) +
        ((if i = 0 then δ else 0) - above (X i) (X (cycNext i))) * W R.row := by
    by_cases h0 : i = 0
    · subst i
      have hact : X (cycNext 0) - X 0 = v - W R.row := by
        obtain ⟨k, l, x, y⟩ := odd_exception
        unfold posCycle at k l; unfold negCycle at x y
        have p := ov.before; have q := ov.after
        unfold X m Mark.actual Mark.vertex Mark.before Mark.after
        cases post <;> cases pos <;>
          simp only [k, l, x, y, RowMark.beginTag, RowMark.endTag, ite_true, ite_false,
            Bool.false_eq_true, show Qval - 2 - Qval = (-2 : ℝ) by ring,
            show -Qval + 2 = 2 - Qval by ring] at p q ⊢ <;>
          first | exact p | exact q
      have hab : above (X 0) (X (cycNext 0)) = 1 := by
        unfold above Cuts.ind
        exact ite_eq_left (by linarith [abs_le.mp ov.bound, ov.wide])
      have hadv : m.advance (oddCycle pos 0) (oddCycle pos (cycNext 0)) =
          R.inc pos 2 (Qval - 2) + (if R.markSign = 1 then 0 else W R.row) := by
        change R.raw (oddCycle pos 0) (oddCycle pos (cycNext 0)) + (if R.markSign = 1 then 0 else W R.row) = _
        rw [R.raw_exception]
      rw [ite_eq_left rfl, hab, hact, hadv, hshift]
    · rw [ite_eq_right h0]
      have hmod' : ModW (W R.row) (X (cycNext i) - X i)
          (m.advance (oddCycle pos i) (oddCycle pos (cycNext i))) := by
        have hm1 := ((hmod (cycNext i)).sub (hmod i)).trans
          (m.advance_mod (oddCycle pos i) (oddCycle pos (cycNext i))).symm
        rw [hEeq (cycNext i), hEeq i] at hm1
        obtain ⟨j, hj⟩ := hm1
        change X (cycNext i) - c - (X i - c) -
          m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) = (j : ℝ) * W R.row at hj
        exact ⟨j, by linarith⟩
      have ha := odd_across pos h0
      have hsh := hshort _ _ (odd_mesh pos i) (odd_mesh pos (cycNext i)) ha
      have hld : longDelta (W R.row) (X i) (X (cycNext i)) = 0 := short_delta hsh
      have herr := abs_le.mp (R.across_error (odd_mesh _ _) (odd_mesh _ _) ha)
      have hbd : 0 < m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) ∧
          m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) < W R.row := by
        change 0 < R.raw _ _ + (if R.markSign = 1 then 0 else W R.row) ∧
          R.raw _ _ + (if R.markSign = 1 then 0 else W R.row) < W R.row
        unfold liftErr at herr
        unfold W at herr ⊢
        have hl : loss false = 8 := rfl
        rcases R.sign_cases with hs | hs <;> rw [hs] at herr ⊢
        · rw [one_mul] at herr; rw [ite_eq_left rfl]; constructor <;> linarith
        · rw [neg_one_mul] at herr; rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
          constructor <;> linarith
      have hec := edge_count hw hbd (by rw [abs_sub_comm]; linarith) hmod'
      rw [hld] at hec
      exact hec
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => edge i)
  rw [sum_next_sub, Finset.sum_add_distrib, m.sum_advance,
    ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : OddIdx) (fun _ => δ),
    ite_eq_left (Finset.mem_univ _)] at sum
  change 0 = ((M : ℝ) - R.markSign) / 2 * W R.row + (δ - descents (m.actual post) pos) * W R.row at sum
  apply mul_right_cancel₀ hw.ne'
  linarith

end RowMark
namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

theorem Jexit_formula8 (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 8 < R.row.size) (pos : Bool) :
    B.Jexit pos = if R.row.size < -R.excGap pos then 1
      else if R.row.size < R.excGap pos then -1 else 0 := by
  unfold Jexit exitHeight exitVertex
  rw [he]
  change J (R.gate pos) R.input pos = _
  have hn := B.exit_neg
  rw [he] at hn
  rw [R.wide_gate hn (by linarith)]
  rw [R.width8 hd, exc_J]
  · cases pos <;> simp only [longDelta, RowMark.excGap, face, Bool.false_eq_true,
      ite_true, ite_false, neg_sub_neg, neg_sub]
  · intro s t hs ht ha
    exact R.short8 hd hs ht ha

theorem exit_descents_ge41 (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 8 < R.row.size) (pos : Bool) :
    41 ≤ descents B.exitHeight pos := by
  have hn := B.exit_neg
  rw [he] at hn
  change R.markSign = -1 at hn
  have hsh : ∀ s t, Mesh s → Mesh t → Across s t →
      |(Mark.row R.idx R.hi R.marked).actual false s - (Mark.row R.idx R.hi R.marked).actual false t| ≤ W R.row := by
    intro s t hs ht ha
    rw [R.width8 hd]
    exact R.short8 hd hs ht ha
  by_cases hw : R.Wrapped pos
  · obtain ⟨_, _, _, ov⟩ := R.wrapped_overlap pos hw
    have hdesc := R.overlap_descents false pos (δ := 0) ov (by
      rw [hn, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]; ring) hsh
    rw [hn] at hdesc
    have hEq : B.exitHeight = (Mark.row R.idx R.hi R.marked).actual false := by
      unfold exitHeight exitVertex; rw [he]; rfl
    rw [hEq, hdesc]; norm_num [M]
  · by_cases hs : R.Sound pos
    · have hd0 := B.exit_descents pos (by rw [he]; exact hs) (by rw [he]; exact hw)
      have hj := B.Jexit_formula8 he hd pos
      rw [hd0, hj]; split_ifs <;> norm_num [M]
    · have hov := (R.outer_alternative pos).resolve_left (fun h => hs (fun _ => h))
      have hdesc := R.overlap_descents false pos (δ := -1) hov.2 (by
        rw [hn, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]; ring) hsh
      rw [hn] at hdesc
      have hEq : B.exitHeight = (Mark.row R.idx R.hi R.marked).actual false := by
        unfold exitHeight exitVertex; rw [he]; rfl
      rw [hEq, hdesc]; norm_num [M]

theorem ent_not_wrapped_of_wide (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 8 < R.row.size) (pos : Bool) : ¬ B.entMark.Wrapped pos := by
  intro hw
  rcases B.entrance with hinit | ⟨j, hj, hm, hent⟩
  · rw [hinit] at hw; exact hw
  let Re : C.RowMark := ⟨j, hj, hm⟩
  rw [hent] at hw
  change Re.Wrapped pos at hw
  have hp := B.ent_pos
  rw [hent] at hp
  change Re.markSign = 1 at hp
  obtain ⟨_, hrad, _, ov⟩ := Re.wrapped_overlap pos hw
  have hsh : ∀ s t, Mesh s → Mesh t → Across s t →
      |(Mark.row Re.idx Re.hi Re.marked).actual true s - (Mark.row Re.idx Re.hi Re.marked).actual true t| ≤ W Re.row := by
    intro s t hs ht ha
    have hcut : Re.cut = W Re.row := by rw [RowMark.cut, ite_eq_right (by linarith)]
    rw [← hcut]
    exact Re.output_short hs ht ha
  have hdesc := Re.overlap_descents true pos (δ := -1) ov (by
    rw [hp, ite_eq_left rfl]; ring) hsh
  rw [hp] at hdesc
  have hEq : B.ent = (Mark.row Re.idx Re.hi Re.marked).actual true := by
    unfold ent entVertex; rw [hent]; rfl
  have h41 := B.exit_descents_ge41 he hd pos
  have hcon := B.conserved pos
  rw [hEq, hdesc] at hcon
  norm_num [M] at hcon
  linarith

theorem J_change (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd8 : Hval + 8 < R.row.size) (pos : Bool) :
    B.Jent pos - B.Jexit pos = 1 := by
  have hn := B.exit_neg
  rw [he] at hn
  change R.markSign = -1 at hn
  have hnw_ent : ∀ p, ¬ B.entMark.Wrapped p := B.ent_not_wrapped_of_wide he hd8
  have no_overlap : ∀ (p : Bool) {v : ℝ},
      R.Overlap (RowMark.beginTag p) (RowMark.endTag p) v →
      (R.row.size < R.excGap (!p) ∨ B.Jent (!p) = 1) → False := by
    intro p v ov spend
    have hd : 114 < R.row.size := by
      have r := ov.zero
      unfold RowMark.radius at r
      linarith [ov.wide]
    have hd' : Hval + 16 < R.row.size := by linarith
    have hs := small_mesh p
    have ht := large_mesh p
    have ha := small_mesh (!p)
    have ee : W R.row = R.row.size := R.wide_width (by linarith)
    have side : (Hval-10 < R.x (small p) ∧ R.x (small p)=R.input (small p)+ -R.row.u) ∨
        (R.x (small p)< -Hval+10 ∧ R.x (small p)=R.input (small p)+R.row.v) := by
      have b := ov.before
      cases p
      · have h := ov.bottom (by norm_num [RowMark.endTag,Qval])
        right
        norm_num [RowMark.beginTag,RowMark.endTag,small,large,Qval,Row.step_down] at h b ⊢
        unfold Row.size at ee
        exact ⟨h.1,by linarith⟩
      have h := ov.top (by norm_num [RowMark.beginTag])
      left
      norm_num [RowMark.beginTag,RowMark.endTag,small,large,Qval,Row.step_up] at h b ⊢
      unfold Row.size at ee
      exact ⟨h.1,by linarith⟩
    have cost : |R.input (large p) + R.row.step p - R.x (small p)| ≤ 8 := by
      cases p
      · have h := (ov.bottom (by norm_num [RowMark.endTag,Qval])).2
        norm_num [RowMark.beginTag,RowMark.endTag,small,large,Qval] at h ⊢
        rw [abs_sub_comm,h]; exact ov.bound
      have h := (ov.top (by norm_num [RowMark.beginTag])).2
      norm_num [RowMark.beginTag,RowMark.endTag,small,large,Qval] at h ⊢
      rw [h]; exact ov.bound
    have outer := R.near_outer hs ht (by rw [rho_sub_comm,exc_rho];norm_num [qval,Qval]) p (by linarith)
    have cen {x y : ℝ} (hp : C.Prefix (R.idx+1) (small (!p)) x)
        (hy : C.Suffix (R.idx+1) x y) (d : |R.x (small p)-x| < Nval-8)
        (o : C.Outer (small (!p)) y) : False := by
      have z := RowMark.central_partner R.hi ha ht
        (by cases p <;>norm_num [large,small,Qval]) (s:=small p)
        (by cases p <;>norm_num [small]) (C.bridge_step R.hi (R.controlled ht).path p)
        (show |R.input (large p) + R.row.step p - R.x (small p)| ≤ 17 by linarith)
        (R.prefix_x hs).2 d outer hp hy
      unfold Outer at o
      linarith [C.r_lt,C.f_lt]
    rcases spend with hl|hi
    · have leg := R.small_legal (!p) hl
      obtain ⟨y,hy⟩ := C.frontier_continue R.hi leg
      have oo := R.small_outer hd' hl (R.small_in (!p) hl) hy
      apply cen (C.prefix_step R.hi (R.controlled ha).path leg) hy _ oo
      have hu := (R.anti_exit hd' (!p)).2
      rw [Bool.not_not] at hu ⊢
      have K : R.row.size ≤ Hval+42 := by rw [← ee,W];linarith [R.k_le]
      rw [abs_lt]
      constructor <;>linarith [abs_lt.mp hu,abs_le.mp cost]
    exact cen (C.track R.hi ha).path (C.fixed_suffix R.hi ha)
      (R.short_tracked hs ha (by cases p <;> norm_num [small]) hd side) (B.ent_inc _ hi).1
  have hsound_all : ∀ p : Bool, R.Sound p := by
    intro p _
    rcases R.outer_alternative p with h | ⟨_, ov⟩
    · exact h
    exfalso
    have other : B.exitMark.Sound (!p) := by
      rw [he]
      change R.Sound (!p)
      intro _
      rcases R.outer_alternative (!p) with h|⟨_,ov'⟩
      · exact h
      obtain ⟨b,hb⟩ := R.strong_span .left .right (by norm_num [Qval,Tval])
      have e : b = p ∨ b = (!p) := by cases b <;> cases p <;> decide
      rcases e with rfl|e
      · linarith [ov.bound]
      rw [e] at hb;linarith [ov'.bound]
    have spend : R.row.size < R.excGap (!p) ∨ B.Jent (!p) = 1 := by
      by_cases hw' : R.Wrapped (!p)
      · right
        obtain ⟨_, _, _, ovw⟩ := R.wrapped_overlap (!p) hw'
        have hsh : ∀ s t, Mesh s → Mesh t → Across s t →
            |(Mark.row R.idx R.hi R.marked).actual false s - (Mark.row R.idx R.hi R.marked).actual false t| ≤ W R.row := by
          intro s t hs ht ha; rw [R.width8 hd8]; exact R.short8 hd8 hs ht ha
        have hdesc := R.overlap_descents false (!p) (δ := 0) ovw (by
          rw [hn, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]; ring) hsh
        rw [hn] at hdesc
        have hEq : B.exitHeight = (Mark.row R.idx R.hi R.marked).actual false := by
          unfold exitHeight exitVertex; rw [he]; rfl
        have hent := B.ent_descents (!p) (hnw_ent (!p))
        have hcon := B.conserved (!p)
        rw [hEq, hdesc] at hcon
        norm_num [M] at hcon hent
        linarith
      · have hj := B.Jexit_formula8 he hd8 (!p)
        have hc := B.J_change_ok (!p) (hnw_ent (!p)) other (by rw [he]; exact hw')
        have hu := B.Jent_le (!p)
        split_ifs at hj
        · linarith
        · left; assumption
        · right; linarith
    exact no_overlap p ov spend
  have hnw_exit : ¬ R.Wrapped pos := by
    intro hw
    obtain ⟨_, _, _, ov⟩ := R.wrapped_overlap pos hw
    have hw' : ¬ R.Wrapped (!pos) := fun h => R.not_both_wrapped (by cases pos <;> simp_all)
    have hj := B.Jexit_formula8 he hd8 (!pos)
    have hc := B.J_change_ok (!pos) (hnw_ent (!pos)) (by rw [he]; exact hsound_all (!pos)) (by rw [he]; exact hw')
    have hu := B.Jent_le (!pos)
    have spend : R.row.size < R.excGap (!pos) ∨ B.Jent (!pos) = 1 := by
      split_ifs at hj
      · linarith
      · left; assumption
      · right; linarith
    exact no_overlap pos ov spend
  exact B.J_change_ok pos (hnw_ent pos) (by rw [he]; exact hsound_all pos) (by rw [he]; exact hnw_exit)


theorem alternative (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 16 < R.row.size) (pos : Bool) :
    (R.row.size < R.excGap pos ∧ B.Jexit pos = -1 ∧ B.Jent pos = 0) ∨
    (|R.excGap pos| ≤ R.row.size ∧ B.Jexit pos = 0 ∧ B.Jent pos = 1) := by
  have hj := B.Jexit_formula he hd pos
  have hc := B.J_change he (by linarith) pos
  have hu := B.Jent_le pos
  split_ifs at hj
  · exfalso; linarith
  · left; exact ⟨by assumption, hj, by linarith⟩
  · right; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hj, by linarith⟩

theorem exit_decrease (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 16 < R.row.size) : ∃ pos, R.row.size < R.excGap pos ∧ B.Jexit pos = -1 := by
  rcases B.alternative he hd true with h | h
  · exact ⟨true, h.1, h.2.1⟩
  rcases B.alternative he hd false with h' | h'
  · exact ⟨false, h'.1, h'.2.1⟩
  exact (B.not_both_increase ⟨h.2.2, h'.2.2⟩).elim
end BlockContext


variable {i : ℕ} {p q y : ℝ}

theorem continue_strip (C : TwoRefContext) (hi : i ≤ C.n) (hp : InStrip p) :
    ∃ y, C.Suffix i p y := by
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    exact ⟨p, by unfold Suffix n; rw [List.drop_length]; exact Run.nil hp⟩
  | of_succ i hi ih =>
    have h := Row.greedy (C.size_bounds i hi).2 hp
    obtain ⟨b, hb⟩ : ∃ b, C.body[i].Legal p b := by
      rcases le_total p C.body[i].mid with e | e
      · exact ⟨true, h.1 e⟩
      · exact ⟨false, h.2 e⟩
    obtain ⟨y, hy⟩ := ih hb
    refine ⟨y, ?_⟩
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact Run.cons hp b hy

namespace RowMark
variable (R : C.RowMark)

theorem order_for_flip (hd : Hval + 8 < R.row.size) (pos : Bool)
    (hl : R.row.size < R.excGap pos) (hb : R.bit (small (!pos)) = (!pos)) :
    0 < face pos (R.input (large pos)) - face pos (R.input (small (!pos))) := by
  have a : Qval-4 < |R.input (small (!pos))-R.input (large (!(!pos)))| := by
    have h := C.joint_directed (b:=2) C.main_valid C.fixedHist R.hi.le (indexOf (large (!(!pos)))) (indexOf (small (!pos)))
    rw [index_val (large_mesh _),index_val (small_mesh _)] at h
    have g := (h (C.inner_budget (by cases pos <;>norm_num [small,Qval])) (opposite_direction (by cases pos <;> norm_num [small,large,Qval]))).1
    have hr : rho (small (!pos)-large (!(!pos))) = Qval := by
      cases pos <;> rw [rho_eq_abs (by norm_num [small,large,Qval])] <;>norm_num [small,large,Qval]
    rw [hr,abs_sub_comm] at g
    norm_num at g ⊢;exact g
  rw [Bool.not_not] at a
  have hu : C.U_main ≤ Qval - 4 := min_le_left _ _
  by_contra! hn
  unfold excGap at hl
  cases pos
  · simp only [face, Bool.false_eq_true, ite_false, Bool.not_false] at hl hn a hb
    rw [abs_of_nonneg (by linarith)] at a
    have hh : W R.row < R.input (small true) - R.input (small false) := by
      rw [R.wide_width (by linarith [C.f_pos])]; linarith
    obtain ⟨y, _, _, _, e⟩ := R.high_up (small_mesh false) (R.cut_info.2.2.2.trans_lt hh) hb
    linarith [cap_le C y, R.row.hv]
  · simp only [face, ite_true, Bool.not_true] at hl hn a hb
    rw [abs_of_nonpos (by linarith)] at a
    have hh : W R.row < R.input (small true) - R.input (small false) := by
      rw [R.wide_width (by linarith [C.f_pos])]; linarith
    obtain ⟨y, _, _, _, e⟩ := R.low_down (small_mesh true) (R.cut_info.2.2.2.trans_lt hh) hb
    linarith [cap_le C y, R.row.hu]


theorem extra_both (hd : Hval + 16 < R.row.size) (pos : Bool)
    (ho : R.row.size < R.excGap (!pos)) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size := by
  have hleg := R.small_legal (!pos) ho
  obtain ⟨y, hy⟩ := C.continue_strip R.hi hleg
  refine ⟨_, y, hy, R.small_outer hd ho (R.small_in (!pos) ho) hy, ?_⟩
  have h := (R.anti_exit (by linarith [C.f_pos]) (!pos)).2
  rw [Bool.not_not, abs_sub_comm] at h
  rw [Bool.not_not, add_sub_add_right_eq_sub]
  linarith

theorem extra_tracked (hd : Hval + 16 < R.row.size) (pos : Bool) (hl : R.row.size < R.excGap pos)
    (_ho : |R.excGap (!pos)| ≤ R.row.size) (hout : C.EndsOuter (small (!pos))) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size := by
  refine ⟨R.output (small (!pos)), _, C.fixed_suffix R.hi (small_mesh _), hout, ?_⟩
  have h := (R.anti_exit (by linarith [C.f_pos]) (!pos)).2
  rw [Bool.not_not, abs_sub_comm, ← face_abs_sub pos, abs_lt] at h
  rw [R.step, ← face_abs_sub pos, face_add, face_add, abs_le]
  rcases (show R.bit (small (!pos)) = pos ∨ R.bit (small (!pos)) = (!pos) by
    cases pos <;> cases R.bit (small (!_)) <;> simp) with he | he
  · rw [he]; constructor <;> linarith
  · have order := R.order_for_flip (by linarith [C.f_pos]) pos hl he
    rw [he]; constructor <;> linarith [face_step pos R.row]
end RowMark

theorem BlockContext.extra_strip (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) (hd : Hval + 16 < R.row.size)
    (pos : Bool) (hl : R.row.size < R.excGap pos) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size ∧ R.row.size < Nval - Qval := by
  suffices h : ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size by
    obtain ⟨s, y, hs, hy, hg⟩ := h
    exact ⟨s, y, hs, hy, hg, by linarith [R.d_upper]⟩
  rcases B.alternative he (by linarith [C.f_pos]) (!pos) with h | h
  · exact R.extra_both hd pos h.1
  · exact R.extra_tracked (by linarith [C.f_pos]) pos hl h.1 (B.ent_inc _ h.2.2).1


def mXi (C : TwoRefContext) (ξ : ℝ) := Qval + min (ξ - C.r) (-C.f - ξ)

theorem extra_endpoint {pos : Bool} (hy : InStrip y) (ho : C.Outer (small (!pos)) y) :
    ∃ ξ, face pos y = Hval - 2 + ξ ∧ -C.f < ξ ∧ ξ ≤ 2 ∧
      Qval - 4 ≤ C.mXi ξ ∧ C.mXi ξ ≤ Qval ∧ C.mXi ξ = C.Phi (large pos + y) := by
  unfold Outer at ho
  rw [← face_abs pos, face_add, face_other] at ho
  have he := (face_strip pos hy).bounds
  let ξ := face pos y - (Hval - 2)
  have hy' : face pos y = Hval - 2 + ξ := by unfold ξ; ring
  have hl : -C.f < ξ := by rcases lt_abs.mp ho with h | h <;> linarith [C.f_lt]
  have hu : ξ ≤ 2 := by linarith
  refine ⟨ξ, hy', hl, hu, ?_, ?_, ?_⟩
  · rw [mXi, add_min, le_min_iff]
    constructor <;> linarith [C.f_lt, C.f_add_r]
  · unfold mXi
    linarith [min_le_left (ξ - C.r) (-C.f - ξ), min_le_right (ξ - C.r) (-C.f - ξ), C.f_add_r]
  · rw [phi_eq_min, ← face_abs pos, face_add, face_large, abs_of_pos (by linarith [C.f_lt]),
      mXi, add_min]
    congr 1 <;> linarith

theorem followed_lower {pos : Bool} {ξ x : ℝ}
    (hy : face pos y = Hval - 2 + ξ) (hl : -C.f < ξ) (hg : |x - y| < Nval - C.mXi ξ) :
    -Qval - 4 - C.f < face pos x := by
  rw [← face_abs_sub pos, abs_lt, mXi] at hg
  have h : -2-C.f < ξ + min (ξ - C.r) (-C.f - ξ) := by
    rw [add_min, lt_min_iff]; constructor <;> linarith [C.f_add_r, C.f_lt]
  linarith

theorem outer_phi {pos : Bool} {x : ℝ} (hx : InStrip x) (hl : -Qval - 4 - C.f < face pos x)
    (ho : C.Outer (large pos) x) :
    Qval + 4 - C.f < |x + small pos| ∧ |x + small pos| < Qval + 6 + C.f ∧
      qval - 4 - C.f < C.Phi (small pos + x) := by
  unfold Outer at ho
  rw [← face_abs pos, face_add, face_large] at ho
  have he := (face_strip pos hx).bounds
  have h : face pos x < -Qval - 2 + C.f := by
    rcases lt_abs.mp ho with h | h <;> linarith [C.f_lt]
  have hb : Qval + 4 - C.f < |x + small pos| ∧ |x + small pos| < Qval + 6 + C.f := by
    rw [← face_abs pos, face_add, face_small, abs_of_neg (by linarith [C.f_lt])]
    constructor <;> linarith
  refine ⟨hb.1, hb.2, ?_⟩
  rw [phi_eq_min, add_comm (small pos), lt_min_iff]
  constructor <;> linarith [C.f_add_r, C.f_lt]

namespace RowMark
variable (R : C.RowMark)

theorem follow_large (pos : Bool) (hl : R.row.size < R.excGap pos) {s y : ℝ}
    (hy : C.Suffix (R.idx + 1) s y) (ho : C.Outer (small (!pos)) y)
    (hgap : |R.input (large pos) + R.row.step pos - s| ≤ R.row.size)
    (hd : R.row.size < Nval - Qval) :
    ∃ x, C.Suffix (R.idx + 1) (R.input (large pos) + R.row.step pos) x ∧
      -Qval - 4 - C.f < face pos x ∧
      (|large pos + x| < C.r ∨ C.Outer (large pos) x) := by
  obtain ⟨ξ, he, hξ, _, _, hu, hm⟩ := extra_endpoint hy.2 ho
  have hp := C.prefix_step R.hi (R.controlled (large_mesh pos)).path (R.large_legal pos hl)
  obtain ⟨x, hx, hf⟩ := follow_strip R.hi hp hy hm.le (by linarith)
  refine ⟨x, hx, followed_lower he hξ hf.last.2, ?_⟩
  exact C.endpoint_alternative (by simpa using hp.append hx)

theorem no_large_decrease (pos : Bool) (hl : R.row.size < R.excGap pos)
    (he : R.excGap pos - R.row.size < qval-4-C.f)
    {s y : ℝ} (hy : C.Suffix (R.idx + 1) s y) (ho : C.Outer (small (!pos)) y)
    (hgap : |R.input (large pos) + R.row.step pos - s| ≤ R.row.size)
    (hd' : R.row.size < Nval - Qval) : False := by
  obtain ⟨x, hx, hlo, ha⟩ := R.follow_large pos hl hy ho hgap hd'
  have h := R.row.size_nonneg.trans_lt hl
  have hin := R.large_in pos hl
  have hs := (R.controlled (small_mesh pos)).path
  rcases ha with hc | ho'
  · have hb := C.central_bridge R.hi hs hin hx hc
      ((large_mesh pos).1.dist (small_mesh pos).1)
    change rho (large pos - small pos) - 4 <
      |(|R.input (small pos) - R.input (large pos)| - R.row.size)| at hb
    rw [rho_sub_comm, exc_rho, ← R.abs_excGap, abs_of_pos h, abs_of_pos (sub_pos.mpr hl)] at hb
    linarith [C.f_pos]
  · have hb := C.splice (C.bridge_step R.hi hs (!pos)) hx
    change C.Phi (small pos + x) <
      |R.input (small pos) + R.row.step (!pos) - (R.input (large pos) + R.row.step pos)| at hb
    rw [bridge_distance R.row hin, ← R.abs_excGap, abs_of_pos h, abs_of_pos (sub_pos.mpr hl)] at hb
    linarith [(outer_phi hx.2 hlo ho').2.2,C.f_lt]
end RowMark

theorem BlockContext.exit_tau (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) : tau R.row ≤ 18+C.f := by
  unfold tau
  by_contra! hn
  have hd : Hval + 18 + C.f < R.row.size := by linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease (R := R) he (by linarith [C.f_pos])
  obtain ⟨s, y, hy, ho, hgap, hd'⟩ := B.extra_strip (R := R) he (by linarith [C.f_pos]) pos hl
  have h := R.exit_exception (by linarith [C.f_pos]) pos hl
  exact R.no_large_decrease pos hl (by linarith [C.f_lt,le_abs_self (R.excGap pos)]) hy ho hgap hd'

theorem BlockContext.exit_twice (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) : tau R.row ≤ 16+2*C.f := by
  unfold tau
  by_contra! hn
  have hd : Hval + 16 + 2*C.f < R.row.size := by linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease (R := R) he (by linarith [C.f_pos])
  obtain ⟨s, y, hy, ho, hgap, hd'⟩ := B.extra_strip (R := R) he (by linarith [C.f_pos]) pos hl
  have h := R.exit_exception (by linarith [C.f_pos]) pos hl
  exact R.no_large_decrease pos hl (by linarith [C.f_lt,le_abs_self (R.excGap pos)]) hy ho hgap hd'

theorem BlockContext.expensive_side (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) (hd : 17+C.f/2 < tau R.row) :
    ∃ pos, R.row.size < R.excGap pos ∧ 2 < C.A (large pos) := by
  unfold tau at hd
  have hh : Hval+16 < R.row.size := by linarith [C.f_pos]
  obtain ⟨pos,hl,_⟩ := B.exit_decrease (R:=R) he (by linarith)
  refine ⟨pos,hl,?_⟩
  by_contra! ha
  have hu := R.retrospective_upper hh pos hl (B:=2) (by norm_num) ha
  rw [← R.abs_excGap] at hu
  obtain ⟨s,y,hy,ho,hgap,hd'⟩ := B.extra_strip he hh pos hl
  exact R.no_large_decrease pos hl (by linarith [C.f_lt,le_abs_self (R.excGap pos)]) hy ho hgap hd'

theorem BlockContext.expensive_outside (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) (hd : 18 < tau R.row)
    (hs : |s|=Qval-2) (h : |R.input s| ≤ tau R.row) : C.A s ≤ 2 := by
  obtain ⟨pos,hl,ha⟩ := B.expensive_side he (by linarith [C.f_lt])
  have ne : s ≠ large pos := by
    intro eq
    rw [eq] at h
    have g := R.abs_excGap pos
    have e : |R.input (small pos)| ≤ Hval := R.mem (small_mesh pos)
    unfold tau at h
    linarith [abs_sub (R.input (small pos)) (R.input (large pos)),le_abs_self (R.excGap pos)]
  have defic : (Hval-C.P_pos C.n)+(C.P_neg C.n+Hval) < 2*C.f := C.total_deficit
  rw [abs_eq (by norm_num [Qval] : 0 ≤ Qval-2)] at hs
  rcases hs with rfl|rfl <;> cases pos <;> norm_num [A,large,Qval] at ha ⊢ <;> norm_num [large,Qval] at ne <;>
    linarith [C.f_lt]

namespace RowMark
variable (R : C.RowMark)

theorem extra_tracked8 (hd : Hval + 8 < R.row.size) (pos : Bool) (hl : R.row.size < R.excGap pos)
    (_ho : |R.excGap (!pos)| ≤ R.row.size) (hout : C.EndsOuter (small (!pos))) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size := by
  refine ⟨R.output (small (!pos)), _, C.fixed_suffix R.hi (small_mesh _), hout, ?_⟩
  have h : |R.input (large pos)-R.input (small (!pos))| ≤ R.row.size := by
    cases pos
    · exact R.short8 hd (large_mesh false) (small_mesh true) (by norm_num [Across,small,large,Qval])
    rw [abs_sub_comm]
    exact R.short8 hd (small_mesh false) (large_mesh true) (by norm_num [Across,small,large,Qval])
  rw [← face_abs_sub pos, abs_le] at h
  rw [R.step, ← face_abs_sub pos, face_add, face_add, abs_le]
  rcases (show R.bit (small (!pos)) = pos ∨ R.bit (small (!pos)) = (!pos) by
    cases pos <;> cases R.bit (small (!_)) <;> simp) with he | he
  · rw [he]; constructor <;> linarith
  · have order := R.order_for_flip (by linarith [C.f_pos]) pos hl he
    rw [he]; constructor <;> linarith [face_step pos R.row]
end RowMark
namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

theorem alternative8 (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 8 < R.row.size) (pos : Bool) :
    (R.row.size < R.excGap pos ∧ B.Jexit pos = -1 ∧ B.Jent pos = 0) ∨
    (|R.excGap pos| ≤ R.row.size ∧ B.Jexit pos = 0 ∧ B.Jent pos = 1) := by
  have hj := B.Jexit_formula8 he hd pos
  have hc := B.J_change he hd pos
  have hu := B.Jent_le pos
  split_ifs at hj
  · exfalso; linarith
  · left; exact ⟨by assumption, hj, by linarith⟩
  · right; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hj, by linarith⟩

theorem exit_decrease8 (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 8 < R.row.size) : ∃ pos, R.row.size < R.excGap pos ∧ B.Jexit pos = -1 := by
  rcases B.alternative8 he hd true with h | h
  · exact ⟨true, h.1, h.2.1⟩
  rcases B.alternative8 he hd false with h' | h'
  · exact ⟨false, h'.1, h'.2.1⟩
  exact (B.not_both_increase ⟨h.2.2, h'.2.2⟩).elim

end BlockContext


def inset (pos : Bool) : ℝ := if pos then Qval-3 else -Qval+3

theorem inset_mesh (pos : Bool) : Mesh (inset pos) := by
  refine ⟨by cases pos <;> norm_num [inset,Label,Qval], ?_⟩
  cases pos
  · norm_num [inset,Qval];simpa using OnMesh.int (-42)
  · norm_num [inset,Qval];simpa using OnMesh.int 42

theorem face_inset (pos : Bool) : face pos (inset pos) = -Qval+3 := by
  cases pos <;> norm_num [face,inset,Qval]

theorem inset_gap (pos : Bool) : rho (small pos-inset pos) = Qval-5 := by
  rw [rho_eq_abs (by cases pos <;> norm_num [small,inset,Qval])]
  cases pos <;> norm_num [small,inset,Qval]

theorem inset_opposite (pos : Bool) : rho (small (!pos)-inset pos) = Qval-1 := by
  rw [rho_eq_abs (by cases pos <;> norm_num [small,inset,Qval])]
  cases pos <;> norm_num [small,inset,Qval]

theorem large_opposite (pos : Bool) : rho (small (!pos)-large pos) = Qval := by
  rw [rho_eq_abs (by cases pos <;> norm_num [small,large,Qval])]
  cases pos <;> norm_num [small,large,Qval]

namespace RowMark
variable (R : C.RowMark)

private theorem spread {s t : ℝ} (hs : Mesh s) (ht : Mesh t) :
    R.output s - R.output t < R.row.size + 41 := by
  rcases le_or_gt (R.output s - R.output t) (W R.row) with l|l
  · linarith [abs_le.mp R.width_error]
  obtain ⟨_,e,h⟩ := R.retained hs ht (R.cut_info.2.2.2.trans_lt l) (.inl l)
  rw [R.step, R.step, e, add_sub_add_right_eq_sub]
  linarith [show C.U_main ≤ Qval-4 from min_le_left _ _]

private theorem signed_spread (pos : Bool) {s t : ℝ} (hs : Mesh s) (ht : Mesh t) :
    face pos (R.output s) - face pos (R.output t) < R.row.size + 41 := by
  cases pos
  · exact R.spread hs ht
  · simp only [face,ite_true,neg_sub_neg]
    exact R.spread ht hs

private theorem entrance_band (pos : Bool) {t : ℝ} (ht : Mesh t)
    (hr : 40 ≤ rho (t-small (!pos)))
    (h : R.cut < face pos (R.output (large (!pos))) - face pos (R.output (small (!pos))))
    (hb : R.bit (small (!pos)) = (!pos))
    (hc : 43 ≤ C.Phi (t+C.height C.n (small (!pos)))) :
    43 < face pos (R.output t) - face pos (R.output (small (!pos))) ∧
    face pos (R.output t) - face pos (R.output (small (!pos))) ≤ 105 := by
  have hy := C.fixed_suffix R.hi (small_mesh (!pos))
  have test (c : Bool) : 43 < |R.input t+R.row.step c - R.output (small (!pos))| :=
    hc.trans_lt (C.splice (C.bridge_step R.hi (R.controlled ht).path c) hy)
  have sep := test (R.bit t)
  rw [← R.step,← face_abs_sub pos] at sep
  constructor
  · rcases lt_abs.mp sep with v|v
    · exact v
    linarith [R.signed_spread pos (large_mesh (!pos)) ht,R.cut_info.2.1]
  by_contra! big
  have low : Hval-20 < R.row.size := by have h' := R.tau_gt;unfold tau at h';linarith
  have high := R.d_upper
  have other := test pos
  rw [← face_abs_sub pos,face_add] at other
  have step := face_step pos R.row
  have bound := R.signed_spread pos ht (small_mesh (!pos))
  rcases (show R.bit t = pos ∨ R.bit t = (!pos) by cases pos <;> cases R.bit t <;> simp) with b|b
  · have bd : |R.input t-R.input (small (!pos))| < Nval-rho (t-small (!pos))+8 :=
      (C.fixed_main R.hi.le ht (small_mesh (!pos))).2
    rw [← face_abs_sub pos,abs_lt] at bd
    rw [R.step, R.step, b, hb, face_add, face_add] at big
    linarith
  rw [R.step t,b,face_add] at big bound
  rcases lt_abs.mp other with e|e <;> linarith

end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

private theorem bend_edge {s t : ℝ} (hs : Mesh s) (ht : Mesh t) (hd : Qval-5 ≤ rho (s-t)) :
    above (B.exitHeight s) (B.exitHeight t) - above (B.ent s) (B.ent t) =
      C.K (C.fixedBit s) B.entVertex B.exitVertex - C.K (C.fixedBit t) B.entVertex B.exitVertex := by
  apply C.count_forward B.ordered B.exit_le B.unmarked (C.fixed_moves _ _ _) (C.fixed_moves _ _ _)
  · intro j _ hu
    have hj : j < C.n := hu.trans_le B.exit_le
    exact ⟨C.rule j hj, (C.rule_spec hj).mono, by rw [fixedBit, dite_eq_left hj],
      by rw [fixedBit, dite_eq_left hj]⟩
  · intro j _ hu
    have h := C.fixed_main (hu.trans B.exit_le) hs ht
    unfold hStar
    constructor <;>linarith

private theorem entrance_bands (pos : Bool) (hinc : B.Jent (!pos) = 1) {ξ : ℝ}
    (he : face pos (C.height C.n (small (!pos))) = Hval-2+ξ) (hl : -C.f < ξ) (hh : ξ < 1-C.f) :
    ∀ t, Mesh t → (t=large pos ∨ t=inset pos) →
      43 < face pos (B.ent t)-face pos (B.ent (small (!pos))) ∧
      face pos (B.ent t)-face pos (B.ent (small (!pos))) ≤ 105 := by
  obtain ⟨_,S,e,b,_⟩ := B.ent_inc _ hinc
  rw [Jent,exc_J _ (B.ent_short (!pos))] at hinc
  have long : S.cut < face pos (S.output (large (!pos))) - face pos (S.output (small (!pos))) := by
    apply lt_of_le_of_lt (S.cut_gate (!pos))
    unfold ent entVertex at hinc
    rw [e] at hinc
    change (if (!pos) then longDelta (S.gate (!pos)) (S.output (small (!pos))) (S.output (large (!pos)))
      else longDelta (S.gate (!pos)) (S.output (large (!pos))) (S.output (small (!pos)))) = 1 at hinc
    cases pos <;> simp only [face,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,
      neg_sub_neg,longDelta] at hinc ⊢ <;> split_ifs at hinc <;> first | assumption | norm_num at hinc
  have eq : S.bit (small (!pos)) = (!pos) := by
    cases pos
    · exact (S.retained (large_mesh true) (small_mesh true) long (.inr (by rw [rho_sub_comm,exc_rho];norm_num [qval]))).2.1.symm.trans b
    simp only [face,Bool.not_true,ite_true,neg_sub_neg] at long
    exact (S.retained (small_mesh false) (large_mesh false) long (.inr (by rw [exc_rho];norm_num [qval]))).2.1.trans b
  intro t ht g
  unfold ent entVertex
  rw [e]
  have rd : 40 ≤ rho (t-small (!pos)) := by
    rw [rho_sub_comm]
    rcases g with rfl|rfl
    · rw [large_opposite];norm_num [Qval]
    rw [inset_opposite];norm_num [Qval]
  apply S.entrance_band pos ht rd long eq
  rw [C.phi_eq_min,← face_abs pos,face_add,he,le_min_iff]
  rcases g with rfl|rfl
  · rw [face_large,abs_of_pos (by linarith [C.f_lt] : 0 < -Qval+2+(Hval-2+ξ))]
    constructor <;> linarith [C.f_lt,C.f_add_r]
  rw [face_inset,abs_of_pos (by linarith [C.f_lt] : 0 < -Qval+3+(Hval-2+ξ))]
  constructor <;> linarith [C.f_lt,C.f_add_r]

private theorem bend_same {s a b e : ℝ} (pos : Bool)
    (ha : 43 < face pos a-face pos e ∧ face pos a-face pos e ≤ 105)
    (hb : 43 < face pos b-face pos e ∧ face pos b-face pos e ≤ 105)
    (sa : 32 < |s-a|) (sb : 32 < |s-b|) :
    above s a + above a e = above s b + above b e := by
  have low : -62 < a-b ∧ a-b < 62 := by
    cases pos <;> simp only [face,ite_true,ite_false,Bool.false_eq_true] at ha hb <;>
      constructor <;> linarith
  have eq : above s a = above s b := by
    unfold above Cuts.ind
    rcases lt_abs.mp sa with v|v <;>rcases lt_abs.mp sb with u|u <;>
      split <;>split <;>first | rfl | linarith
  rw [eq]
  cases pos <;> simp only [face,ite_true,ite_false,Bool.false_eq_true] at ha hb <;>
    unfold above Cuts.ind <;>split_ifs <;>first | rfl | linarith

private theorem bend_transfer (pos : Bool) (hinc : B.Jent (!pos) = 1) {ξ : ℝ}
    (he : face pos (C.height C.n (small (!pos))) = Hval-2+ξ) (hl : -C.f < ξ) (hh : ξ < 1-C.f) :
    above (B.exitHeight (small pos)) (B.exitHeight (large pos)) +
      above (B.exitHeight (large pos)) (B.exitHeight (small (!pos))) =
    above (B.exitHeight (small pos)) (B.exitHeight (inset pos)) +
      above (B.exitHeight (inset pos)) (B.exitHeight (small (!pos))) := by
  have hs := small_mesh pos
  have hu := small_mesh (!pos)
  have ha := large_mesh pos
  have hb := inset_mesh pos
  have h₁ := B.bend_edge hs ha (by rw [exc_rho]; norm_num [Qval,qval])
  have h₂ := B.bend_edge ha hu (by rw [rho_sub_comm,large_opposite];linarith)
  have h₃ := B.bend_edge hs hb (inset_gap pos).ge
  have h₄ := B.bend_edge hb hu (by rw [rho_sub_comm,inset_opposite];linarith)
  have bands := B.entrance_bands pos hinc he hl hh
  have hsa := (C.fixed_main B.ent_le hs ha).1
  have hsb := (C.fixed_main B.ent_le hs hb).1
  rw [exc_rho] at hsa
  rw [inset_gap] at hsb
  have eq := bend_same (s:=B.ent (small pos)) pos (bands _ ha (.inl rfl)) (bands _ hb (.inr rfl))
    (by unfold ent;linarith) (by unfold ent;linarith)
  linarith only [eq,h₁,h₂,h₃,h₄]

end BlockContext

namespace RowMark
variable (R : C.RowMark)

private theorem feed_drop (pos : Bool) {t y j : ℝ} (hj : 0 ≤ j) (ht : Mesh t)
    (gt : -Qval+2 ≤ face pos t ∧ face pos t ≤ -Qval+2+j)
    (hd : Hval+17+C.f/2 < R.row.size)
    (hf2 : 2/3 ≤ C.f)
    (decr : R.row.size < face pos (R.input t)-face pos (R.input (small pos)))
    (upper : face pos (R.input t)-face pos (R.input (small pos)) < 3*Qval+10-j)
    (orient : 0 < face pos (R.input t)-face pos (R.input (small (!pos))) ∧
      face pos (R.input t)-face pos (R.input (small (!pos))) < R.row.size)
    (hy : C.Suffix (R.idx+1) (R.output (small (!pos))) y)
    (price : 3*Qval-2-C.f-j ≤ face pos y+C.Phi (t+y)) : False := by
  have hin : Inward (R.input t) (R.input (small pos)) pos := by
    cases pos <;>simp only [face,Inward,ite_true,ite_false,Bool.false_eq_true] at decr ⊢ <;>linarith
  have leg := R.legal_inward ht (small_mesh pos)
    (by rw [abs_sub_comm,← face_abs_sub pos];linarith [le_abs_self (face pos (R.input t)-face pos (R.input (small pos)))]) hin
  have hp := C.prefix_step R.hi (R.controlled ht).path leg
  have step : |R.input t+R.row.step pos-R.output (small (!pos))| ≤ R.row.size := by
    rw [R.step,← face_abs_sub pos,face_add,face_add,abs_le]
    rcases (show R.bit (small (!pos)) = pos ∨ R.bit (small (!pos)) = (!pos) by
      cases pos <;> cases R.bit (small (!_)) <;> simp) with e|e
    · rw [e];constructor <;>linarith
    rw [e]; constructor <;>linarith [face_step pos R.row]
  have maxp : C.Phi (t+y) ≤ Qval := by
    unfold Phi;linarith [abs_nonneg (|t+y|-C.R)]
  obtain ⟨x,hx,hf⟩ := follow_strip R.hi hp hy le_rfl (by linarith [R.d_upper])
  have lo : -Qval-2-C.f-j < face pos x := by
    have f := hf.last.2
    rw [← face_abs_sub pos,abs_lt] at f
    linarith
  have hi := (face_strip pos hx.2).bounds
  have test := C.splice (C.bridge_step R.hi (R.controlled (small_mesh pos)).path (!pos)) hx
  change C.Phi (small pos+x) < |R.input (small pos)+R.row.step (!pos) - (R.input t+R.row.step pos)| at test
  rw [bridge_distance R.row hin,abs_sub_comm (R.input (small pos)),← face_abs_sub pos (R.input t) (R.input (small pos)),
    abs_of_pos (by linarith : 0 < face pos (R.input t)-face pos (R.input (small pos))),
    abs_of_pos (by linarith : 0 < face pos (R.input t)-face pos (R.input (small pos))-R.row.size)] at test
  have charge : Qval-7-C.f/2-j ≤ C.Phi (small pos+x) := by
    rw [C.phi_eq_min,← face_abs pos,face_add,face_small,le_min_iff]
    have h := C.endpoint_alternative (by simpa using hp.append hx : Strip C.body (C.w+t) x)
    rw [← face_abs pos,face_add] at h
    rcases h with h|h
    · rw [abs_lt] at h
      rw [abs_of_pos (by linarith [C.r_lt] : 0 < -2+face pos x)]
      constructor <;>linarith [C.r_lt,C.f_lt,C.f_add_r]
    rcases lt_abs.mp h with h|h
    · linarith [C.f_lt]
    rw [abs_of_neg (by linarith [C.f_lt] : -2+face pos x<0)]
    constructor <;>linarith [C.r_lt,C.f_lt,C.f_add_r]
  linarith

end RowMark

private theorem feed_price (pos : Bool) {ξ t y j : ℝ}
    (gt : (face pos t = -Qval+3 ∧ j=1) ∨ (face pos t = -Qval+2 ∧ j=0 ∧ 1-C.f ≤ ξ))
    (he : face pos y = Hval-2+ξ) (hl : -C.f < ξ) :
    3*Qval-2-C.f-j ≤ face pos y+C.Phi (t+y) := by
  rw [C.phi_eq_min,← face_abs pos,face_add,add_min,le_min_iff]
  rcases gt with h|⟨h,h'⟩ <;>
    rw [abs_of_pos (show 0 < face pos t + face pos y by linarith [C.f_lt])] <;>
    constructor <;>linarith [C.f_add_r,C.f_lt]

namespace RowMark
variable (R : C.RowMark)

theorem restore_exact {i : ℕ} {p t K : ℝ} (hi : i ≤ C.n)
    (hp : C.Prefix i t p) (hk : K ≤ Qval) (ht : K ≤ C.Phi (t + C.own t C.n))
    (side : if 0 < t then p-C.own t i < Nval-K else C.own t i-p < Nval-K) :
    ∃ y, C.Suffix i p y ∧ C.gap C.n t y ≤ Nval-K := by
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    refine ⟨p, by unfold Suffix n;rw [List.drop_length];exact .nil hp.2,?_⟩
    have a := C.A_bounds t
    have b := hp.2.bounds
    unfold gap own
    unfold own at side
    unfold A at a
    split at side <;> rename_i c <;> simp only [c,↓reduceIte] at side a ⊢ <;>
      rw [abs_le] <;>constructor <;>linarith [C.f_lt]
  | of_succ i hi ih =>
    by_cases h : |p-C.own t i| < Nval-K
    · obtain ⟨y,hy,hg⟩ := follow_strip hi.le hp ((C.own t).drop i hi.le) ht h
      exact ⟨y,hy,hg.last.2.le⟩
    obtain ⟨b,hb,_,_⟩ := C.follow_step (t:=t) (K:=0) hi hp.2
      (by change 0 < |p - _|;linarith)
      (by rw [sub_zero];exact strip_distance hp.2 ((C.own t).mem _ hi.le))
    have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧ C.body[i].step c ≤ C.body[i].v := by
      cases c <;>simp only [Row.step_down,Row.step_up] <;>
        constructor <;>linarith [C.body[i].hu,C.body[i].hv]
    have hd := (C.size_bounds i hi).2
    unfold Row.size at hd
    have hs : if 0 < t then p+C.body[i].step b-C.own t (i+1) < Nval-K
        else C.own t (i+1)-(p+C.body[i].step b) < Nval-K := by
      rw [C.ref_step t hi]
      rw [abs_lt] at h
      split at side <;>rename_i c <;>simp only [c,↓reduceIte] <;>
        by_contra! bad <;>apply h <;>constructor <;>
        linarith [bounds b,bounds (C.refBit t i hi)]
    obtain ⟨y,hy,hg⟩ := ih (C.prefix_step hi hp hb) hs
    refine ⟨y,?_,hg⟩
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact .cons hp.2 b hy

private theorem inset_recovery (hd : Hval + 16 < R.row.size) (pos : Bool)
    (hl : R.row.size < face pos (R.input (inset pos)) - face pos (R.input (small pos))) :
    ∃ Y, C.Suffix R.idx (R.input (inset pos)) Y ∧ Accurate (inset pos) Y 2 := by
  have ht := (inset_mesh pos).1
  have hp := (R.controlled (inset_mesh pos)).path
  let K := |inset pos| + C.A (inset pos) - 2
  have e : |inset pos| = Qval-3 := by cases pos <;> norm_num [inset,Qval]
  have hk : K ≤ Qval := by unfold K;linarith [C.A_bounds (inset pos),C.f_lt]
  have price : K ≤ C.Phi (inset pos + C.own (inset pos) C.n) := by
    rw [C.phi_eq_min,C.own_end ht,le_min_iff]
    unfold K
    constructor <;>linarith [C.A_bounds (inset pos),C.f_add_r,C.f_lt]
  have hs : 0 < face pos (R.input (inset pos)) := by
    have h₀ := (face_strip pos (R.mem (small_mesh pos))).bounds
    linarith
  have hm := ((C.own (inset pos)).mem R.idx R.hi.le).bounds
  have side : if 0 < inset pos then R.input (inset pos)-C.own (inset pos) R.idx < Nval-K
      else C.own (inset pos) R.idx-R.input (inset pos) < Nval-K := by
    cases pos
    · rw [ite_eq_right (by norm_num [inset, Qval] : ¬ 0 < inset false)]
      change 0 < R.input (inset false) at hs
      linarith
    rw [ite_eq_left (by norm_num [inset, Qval] : 0 < inset true)]
    change 0 < -R.input (inset true) at hs
    linarith
  obtain ⟨Y,hy,hY⟩ := restore_exact R.hi.le hp hk price side
  exact ⟨Y,hy,C.accurate_end ht (by simpa using hp.append hy) hY le_rfl (by unfold K;linarith)⟩

private theorem inset_upper (hd : Hval + 16 < R.row.size) (pos : Bool)
    (hl : R.row.size < face pos (R.input (inset pos)) - face pos (R.input (small pos))) :
    |R.input (small pos) - R.input (inset pos)| < Nval - (Qval-5) + 4 := by
  obtain ⟨Y, hy, hY⟩ := R.inset_recovery hd pos hl
  have prev (j : ℕ) (hj : j ≤ R.idx) : C.Suffix j (C.height j (inset pos)) Y := by
    induction hj using Nat.decreasingInduction with
    | self => exact hy
    | of_succ j hj ih =>
      have hj' : j < C.n := hj.trans R.hi
      unfold Suffix
      rw [List.drop_eq_getElem_cons hj']
      exact Run.cons (C.track hj'.le (inset_mesh pos)).path.2 _
        (by rw [← C.height_step hj']; exact ih)
  have ht := (inset_mesh pos).1
  have hs := (small_mesh pos).1
  have dist := ht.dist hs
  have hd' := ht.direction (by cases pos <;> norm_num [inset, small, Qval] :
      |small pos| ≤ |inset pos|)
  have lower (j : ℕ) (hj : j < R.idx) :
      rho (inset pos - small pos) - 4 <
      |C.height j (small pos) - C.height j (inset pos)| := by
    have h := C.suffix_test ht dist hd'
      (C.track (hj.trans R.hi).le (small_mesh pos)).path.bridge (prev j hj.le) hY
    linarith
  have h := C.joint_upper (P := fun j => C.height j (small pos))
    (Q := fun j => C.height j (inset pos)) (L := 4) R.hi.le dist (by linarith [C.f_pos])
    (C.height_start (small_mesh pos)) (C.height_start (inset_mesh pos)) lower
    (fun j _ hj => ⟨C.rule j hj, (C.rule_spec hj).mono, C.height_step hj _, C.height_step hj _⟩)
  rw [rho_sub_comm, inset_gap] at h
  exact h

end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

private theorem bend_exit (pos : Bool) {s a b e d : ℝ}
    (dl : Hval+17 < d) (du : d ≤ Hval+20)
    (ha : d+Qval-10 < face pos a-face pos s)
    (ea : |e-a| < d-Qval+8) (eb : |e-b| < d-Qval+9)
    (la : Qval-4 < |e-a|) (lb : Qval-5 < |e-b|) (sb : 32 < |s-b|) (ia : InStrip s) (ie : InStrip e)
    (eq : above s a + above a e = above s b + above b e) :
    d < face pos b-face pos s ∧
    0 < face pos b-face pos e ∧ face pos b-face pos e < d := by
  rw [← face_abs_sub pos,abs_lt] at ea
  have ha' := (face_strip pos ia).bounds
  have he := (face_strip pos ie).bounds
  rw [← face_abs_sub pos,abs_lt] at eb
  rw [← face_abs_sub pos] at la lb
  have h : 0 < face pos a-face pos e := by rcases lt_abs.mp la with h|h <;>linarith
  have h' : 0 < face pos b-face pos e := by
    by_contra! rev
    have g : face pos s < face pos b := by
      rw [← face_abs_sub pos] at sb
      rcases lt_abs.mp sb with m|m <;>linarith
    have z : face pos b < face pos e := by rcases lt_abs.mp lb with h|h <;>linarith
    cases pos <;>simp only [face,ite_true,Bool.false_eq_true,ite_false] at ha h rev g z <;>
      unfold above Cuts.ind at eq <;>split_ifs at eq <;>linarith
  rcases lt_abs.mp lb with b|b <;>refine ⟨?_,h',?_⟩ <;>linarith

theorem exit_tuned (hexit : B.exitMark = .row R.idx R.hi R.marked) : tau R.row ≤ 17+C.f/2 := by
  by_contra! bad
  have upper := B.exit_tau hexit
  have hf2 : 2/3 ≤ C.f := by linarith [B.exit_twice hexit]
  have dl : Hval+17+C.f/2 < R.row.size := by unfold tau at bad;linarith
  have du : R.row.size ≤ Hval+20 := by unfold tau at upper;linarith [C.f_lt]
  have hd : Hval+16 < R.row.size := by linarith [C.f_pos]
  obtain ⟨pos,hdec,high⟩ := B.expensive_side hexit (by linarith)
  have hinc : B.Jent (!pos) = 1 := by
    rcases B.alternative hexit (by linarith) (!pos) with h|h
    · have debt : C.A (large (!pos)) ≤ 2 := by
        have m : Hval - C.P_pos C.n + (C.P_neg C.n + Hval) < 2*C.f := C.total_deficit
        cases pos <;>norm_num [A,large,Qval] at high ⊢ <;>linarith [C.f_lt]
      have u := R.retrospective_upper hd (!pos) h.1 (B:=2) (by norm_num) debt
      rw [← R.abs_excGap] at u
      obtain ⟨s,y,hy,ho,hg,hsize⟩ := B.extra_strip hexit hd (!pos) h.1
      exact (R.no_large_decrease (!pos) h.1 (by linarith [C.f_lt,le_abs_self (R.excGap (!pos))])
        hy ho hg hsize).elim
    exact h.2.2
  have hlow : R.row.size+Qval-10 < R.excGap pos := by
    by_contra! h
    obtain ⟨s,y,hy,ho,hg,hsize⟩ := B.extra_strip hexit hd pos hdec
    exact R.no_large_decrease pos hdec (by linarith [C.f_lt]) hy ho hg hsize
  have u := R.retrospective_upper hd pos hdec (B:=4) (by norm_num) (by linarith [C.A_bounds (large pos),C.f_lt])
  rw [← R.abs_excGap] at u
  obtain ⟨i,j⟩ := R.anti_exit (by linarith) (!pos)
  rw [Bool.not_not] at i j
  have haux : 0 < face pos (R.input (large pos))-face pos (R.input (small (!pos))) ∧
      face pos (R.input (large pos))-face pos (R.input (small (!pos))) < R.row.size := by
    rw [← face_abs_sub pos] at i j
    unfold RowMark.excGap at hlow
    have low := (face_strip pos (R.mem (small_mesh pos))).bounds
    have hi := (face_strip pos (R.mem (small_mesh (!pos)))).bounds
    rcases lt_abs.mp i with v|v <;>constructor <;>linarith [abs_lt.mp j]
  have hy := C.fixed_suffix R.hi (small_mesh (!pos))
  obtain ⟨ξ,he,hl,_,_,_,_⟩ := extra_endpoint hy.2 (B.ent_inc _ hinc).1
  by_cases a : 1-C.f ≤ ξ
  · exact R.feed_drop pos (j:=0) le_rfl (large_mesh pos) (by rw [face_large];constructor <;>linarith) dl hf2 hdec
      (by change R.excGap pos < _;linarith [le_abs_self (R.excGap pos)]) haux hy
      (feed_price pos (.inr ⟨face_large pos,rfl,a⟩) he hl)
  have transfer := B.bend_transfer pos hinc he hl (lt_of_not_ge a)
  unfold exitHeight exitVertex at transfer
  rw [hexit] at transfer
  have hs := small_mesh (!pos)
  have ht := inset_mesh pos
  have opp : small (!pos)*inset pos ≤ 0 := by cases pos <;>norm_num [small,inset,Qval]
  have ee := R.exit_opposite (by linarith) hs ht opp
    (by cases pos <;>norm_num [small,inset,Qval]) (by rw [inset_opposite];linarith)
  have q := C.joint_directed (b:=2) C.main_valid C.fixedHist R.hi.le (indexOf (inset pos)) (indexOf (small (!pos)))
  rw [index_val ht,index_val hs] at q
  have ell := (q (C.inner_budget (by cases pos <;>norm_num [small,Qval])) (opposite_direction opp)).1
  rw [abs_sub_comm] at ell
  have sbb := (C.fixed_main R.hi.le (small_mesh pos) ht).1
  rw [inset_gap] at sbb
  rw [inset_opposite] at ee ell
  change _ < |R.input _ - R.input _| at ell
  obtain ⟨hdec',gap⟩ := bend_exit pos (by linarith [C.f_pos]) du (s:=R.input (small pos)) (a:=R.input (large pos))
    (b:=R.input (inset pos)) (e:=R.input (small (!pos))) hlow j (by linarith) i
    (by linarith) (by linarith) (R.mem (small_mesh pos)) (R.mem hs) transfer
  have new := R.inset_upper hd pos hdec'
  rw [abs_sub_comm,← face_abs_sub pos] at new
  exact R.feed_drop pos (j:=1) (by norm_num) ht (by rw [face_inset];constructor <;>linarith) dl hf2 hdec'
    (by linarith [le_abs_self (face pos (R.input (inset pos))-face pos (R.input (small pos)))])
    gap hy (feed_price pos (.inl ⟨face_inset pos,rfl⟩) he hl)

theorem exit_eighteen (hexit : B.exitMark = .row R.idx R.hi R.marked) : tau R.row ≤ 18 := by
  linarith [B.exit_tuned hexit,C.f_lt]
end BlockContext

theorem BlockContext.exit_small8 (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked)
    (hp : |R.input 2| ≤ 8) (hm : |R.input (-2)| ≤ 8) :
    tau R.row ≤ 8 := by
  unfold tau
  by_contra! hn
  obtain ⟨pos,hl,_⟩ := B.exit_decrease8 (R:=R) he (by linarith)
  have h := R.abs_excGap pos
  have hy : |R.input (large pos)| ≤ Hval := R.mem (large_mesh pos)
  have hu : |R.input (small pos)| ≤ 8 := by cases pos; exact hm; exact hp
  linarith [abs_sub (R.input (small pos)) (R.input (large pos)),le_abs_self (R.excGap pos)]

theorem BlockContext.exit_small (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked)
    (hp : |R.input 2| ≤ C.smallRadius) (hm : |R.input (-2)| ≤ C.smallRadius) :
    tau R.row ≤ 10 := by
  have e : C.smallRadius ≤ 8 := by unfold smallRadius; linarith [C.f_lt]
  linarith [B.exit_small8 he (hp.trans e) (hm.trans e)]

theorem exit_is_final_or_close (B : C.BlockContext) :
    B.exitMark = .final ∨ ∃ idx hi hm, B.exitMark = .row idx hi hm ∧
      -20 < C.body[idx].size - Hval ∧ C.body[idx].size - Hval ≤ 20 := by
  rcases B.exit with he | ⟨idx, hi, hm, he⟩
  · exact .inl he
  let R : C.RowMark := ⟨idx, hi, hm⟩
  refine .inr ⟨idx, hi, hm, he, R.tau_gt, ?_⟩
  change R.row.size - Hval ≤ 20
  have h := B.exit_tau (R:=R) he
  unfold tau at h
  linarith [C.f_lt]

end TwoRefContext
end C95
