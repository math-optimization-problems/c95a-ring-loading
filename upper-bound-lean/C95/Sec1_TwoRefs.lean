module


public import C95.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-
Derived from Jing Qian, C95 (2026), revision 0e56915.
MIT license, reproduced in LICENSE.
Numerical calibration (Q = 45, 56/45 bound) and downstream adaptations belong to this development.
-/

@[expose] public section
noncomputable section
namespace C95

structure TwoRefContext where
  body : List Row
  lastRow : Row
  normalized : Normalized (body ++ [lastRow])
  near : |lastRow.size / 2 - Qval| < 1
  P_pos : StripPath body
  P_neg : StripPath body
  start_pos : |P_pos 0 - lastRow.mid| < 2
  start_neg : |P_neg 0 - lastRow.mid| < 2
  end_pos : Hval - 2 * (Qval + 1 - lastRow.size / 2) < P_pos body.length
  end_neg : P_neg body.length < -Hval + 2 * (Qval + 1 - lastRow.size / 2)

  total_deficit : (Hval - P_pos body.length) + (P_neg body.length + Hval) <
    2 * (Qval + 1 - lastRow.size / 2)

namespace TwoRefContext
variable (C : TwoRefContext)

abbrev n := C.body.length
abbrev w := C.lastRow.mid
abbrev R := C.lastRow.size / 2
abbrev f := Qval + 1 - C.R
abbrev r := C.R - hval

theorem no_cheap_word : NoCheap (C.body ++ [C.lastRow]) (Nval + hval) :=
  C.normalized.no_cheap_word

theorem size_bounds (i : ℕ) (hi : i < C.n) :
    0 < C.body[i].size ∧ C.body[i].size ≤ Nval :=
  C.normalized.sizes _ (List.mem_append_left _ (List.getElem_mem hi))

theorem f_pos : 0 < C.f := by unfold f R; linarith [(abs_lt.mp C.near).2]
theorem r_pos : 0 < C.r := by unfold r R; linarith [(abs_lt.mp C.near).1]
theorem f_add_r : C.f + C.r = 2 := by unfold f r; linarith
theorem f_lt : C.f < 2 := by linarith [C.f_add_r, C.r_pos]
theorem r_lt : C.r < 2 := by linarith [C.f_add_r, C.f_pos]

open Classical in
def threshold (C : TwoRefContext) : ℝ := if C.f ≤ 5 / 3 then 41 else 42 - C.r
def trialBudget (C : TwoRefContext) : ℝ := C.threshold / 2
def testGap (C : TwoRefContext) : ℝ := Qval - C.trialBudget
abbrev clipBudget := 13 - C.f
abbrev smallRadius := 5 + C.f
abbrev corridor := 17 - C.f

theorem budget_le : C.trialBudget ≤ 21 := by
  unfold trialBudget threshold
  split_ifs <;> linarith [C.r_pos]
theorem threshold_le : C.threshold ≤ Tval := by
  unfold threshold Tval
  split_ifs <;> linarith [C.r_pos]
theorem threshold_ge : 41 ≤ C.threshold := by
  unfold threshold
  split_ifs <;> linarith [C.f_add_r]
theorem gap_le : C.testGap ≤ hStar + 1 / 2 := by
  unfold testGap trialBudget threshold Qval hStar
  split_ifs <;> linarith [C.f_add_r]
theorem gap_ge : 24 ≤ C.testGap := by
  unfold testGap trialBudget threshold Qval
  split_ifs <;> linarith [C.r_pos]
theorem budget_ge : 41 / 2 ≤ C.trialBudget := by
  unfold trialBudget threshold
  split_ifs <;> linarith [C.f_add_r]
theorem threshold_add_two_testGap : C.threshold + 2 * C.testGap = Hval := by
  unfold testGap trialBudget Qval Hval
  ring

theorem body_nonempty : 1 ≤ C.n := by
  by_contra! h
  have hn : C.body.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  have hp := C.end_pos
  have hm := C.end_neg
  rw [hn] at hp hm
  have hf : Qval + 1 - C.lastRow.size / 2 < 2 := C.f_lt
  linarith [(abs_lt.mp C.start_pos).2, (abs_lt.mp C.start_neg).1]

end TwoRefContext

namespace Cuts
open scoped Classical

def exceptional (a : Row) : Prop := 2 * hval < a.size ∧ a.size < Nval - 2 * hval
abbrev margin (a : Row) := Qval + 1 - a.size / 2

def Pair (rs : List Row) (a : Row) : Prop :=
  ∃ x y z v, Strip rs x y ∧ |x - a.mid| ≤ margin a ∧
    Strip rs z v ∧ |z - a.mid| ≤ margin a ∧
    (Hval - y) + (v + Hval) < 2 * margin a

def Missing (rs : List Row) : Prop :=
  ∀ (b : List Row) (a : Row), Reorder rs (b ++ [a]) → exceptional a → Pair b a → False

def deficits (b : List Row) (a : Row) : Set ℝ :=
  {d | d = 2 * margin a ∨
    ∃ x y, Strip b x y ∧ |x - a.mid| ≤ margin a ∧ d = Hval - y}

theorem deficits_nonempty (b : List Row) (a : Row) : (deficits b a).Nonempty :=
  ⟨_, .inl rfl⟩

theorem split_bounds {a : Row} (b : List Row) (he : exceptional a) :
    0 ≤ sInf (deficits b a) ∧ sInf (deficits b a) ≤ 2 * margin a := by
  have le : ∀ d ∈ deficits b a, 0 ≤ d := by
    intro d hd
    rcases hd with rfl | ⟨_, _, hp, _, rfl⟩
    · unfold margin
      linarith [he.2]
    linarith [hp.2.bounds]
  exact ⟨le_csInf (deficits_nonempty b a) le, csInf_le ⟨0, le⟩ (.inl rfl)⟩

def bias (b : List Row) (a : Row) : ℝ :=
  if exceptional a then sInf (deficits b a) - margin a else 0

theorem bias_fits (b : List Row) (a : Row) (h : a.size ≤ Nval) :
    |bias b a| ≤ (Nval - a.size) / 2 := by
  rw [bias, abs_le]
  split
  · next he =>
    have e := split_bounds b he
    simp only [margin] at *
    constructor <;> linarith
  · constructor <;> linarith

theorem barriers {rs b : List Row} {a : Row} {p z : ℝ}
    (hm : Missing rs) (ho : Reorder rs (b ++ [a])) (hd : 2 * hval < a.size)
    (hp : Strip b p (-z)) :
    (p ≤ a.mid + bias b a → p - z - a.u ≤ hval) ∧
    (a.mid + bias b a ≤ p → -hval ≤ p - z + a.v) := by
  have hz := hp.2.bounds
  have hu : a.u = a.mid + a.size / 2 := by unfold Row.mid Row.size; ring
  have hv : a.v = a.size / 2 - a.mid := by unfold Row.mid Row.size; ring
  by_cases he : exceptional a
  · have eq : margin a = Qval + 1 - a.size / 2 := rfl
    have ⟨lo, hi⟩ := split_bounds b he
    rw [bias, ite_eq_left he]
    constructor
    · intro h
      by_contra! hbad
      have hstrict : Hval - -z < sInf (deficits b a) := by linarith
      have hstart : |p - a.mid| ≤ margin a := by
        rw [abs_le]; constructor <;> linarith
      have hs : BddBelow (deficits b a) := by
        refine ⟨0, ?_⟩
        intro d e
        rcases e with rfl|⟨_,_,u,_,rfl⟩
        · linarith
        linarith [u.2.bounds]
      exact hstrict.not_ge (csInf_le hs (.inr ⟨p, -z, hp, hstart, rfl⟩))
    · intro h
      by_contra! hbad
      have hstart : |p - a.mid| ≤ margin a := abs_le.mpr ⟨by linarith, by linarith⟩
      have hstrict : sInf (deficits b a) < 2*margin a - (-z + Hval) := by linarith
      apply hstrict.not_ge
      refine le_csInf (deficits_nonempty b a) ?_
      intro d e
      rcases e with rfl|⟨x,y,u,v,rfl⟩
      · linarith
      by_contra! he'
      exact hm b a ho he ⟨x, y, p, -z, u, v, hp, hstart, by linarith⟩
  · have hge : Nval - 2 * hval ≤ a.size := le_of_not_gt fun h => he ⟨hd, h⟩
    rw [bias, ite_eq_right he]
    constructor <;> intro h <;> linarith


def wrap (l r : List Row) := r ++ l.map Row.swap

def forward (l : List Row) (a : Row) (r : List Row) :=
  a.mid + bias (wrap l r).reverse a

def backward (l : List Row) (a : Row) (r : List Row) :=
  -a.mid + bias (wrap l r) a.swap

def Allows (c p : ℝ) (b : Bool) := if b then p ≤ c else c ≤ p

theorem legal_forward {l r : List Row} {a : Row} {x : ℝ} {b : Bool}
    (h : a.size ≤ Nval) (hx : InStrip x) (ha : Allows (forward l a r) x b) :
    InStrip (x + a.step b) := by
  have ht := abs_le.mp (bias_fits (wrap l r).reverse a h)
  cases b
  · apply (Row.legal_down hx).mpr
    change a.mid + _ ≤ x at ha
    simp only [Row.mid, Row.size] at *
    linarith
  · apply (Row.legal_up hx).mpr
    change x ≤ a.mid + _ at ha
    simp only [Row.mid, Row.size] at *
    linarith

theorem legal_backward {l r : List Row} {a : Row} {z : ℝ} {b : Bool}
    (h : a.size ≤ Nval) (hz : InStrip z) (ha : Allows (backward l a r) z (!b)) :
    InStrip (z - a.step b) := by
  have ht := abs_le.mp (bias_fits (wrap l r) a.swap (by simpa using h))
  rw [Row.swap_size] at ht
  cases b <;> simp only [Allows, backward, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true, Row.step_up, Row.step_down, InStrip, abs_le] at ha ⊢ <;>
    simp only [Row.mid, Row.size] at * <;> constructor <;> linarith [hz.bounds, a.hu, a.hv]

def ind (p q : ℝ) : ℝ := if p > q then 1 else 0
def weight (a : Row) (b : Bool) : ℝ := if 2 * hval < a.size ∧ b then 1 else 0

theorem crossing {rs l r : List Row} {a : Row} {p z x : ℝ} {bf bg : Bool}
    (hm : Missing rs) (ho : Reorder rs (l ++ a :: r))
    (hf : Strip l x p) (hg : Strip r z (-x))
    (h₁ : hval < |p - (z - a.step bg)|) (h₂ : hval < |p + a.step bf - z|)
    (hF : Allows (forward l a r) p bf) (hG : Allows (backward l a r) z (!bg)) :
    ind (p + a.step bf) z - ind p (z - a.step bg) = weight a bf - weight a bg := by
  by_cases heq : bf = bg
  · subst bg
    simp only [ind, gt_iff_lt, sub_lt_iff_lt_add, sub_self]
  by_cases hd : 2 * hval < a.size
  · have ho₁ : Reorder rs (wrap l r ++ [a.swap]) := by
      have he : Reorder rs ((l ++ [a]) ++ r) := by simpa using ho
      simpa [wrap] using he.skew
    have ho₂ : Reorder rs ((wrap l r).reverse ++ [a]) := by
      have he : Reorder rs ([a.swap] ++ (wrap l r).reverse) := by simpa using ho₁.rev
      simpa using he.skew
    have h₀ : Strip (wrap l r) z (-p) := hg.append (hf.swapNeg fun _ => InStrip.neg)
    have hr : Strip (wrap l r).reverse p (-z) := by
      simpa using h₀.revNeg (fun _ => InStrip.neg)
    have hA := barriers hm ho₂ hd hr
    have hB := barriers hm ho₁ (by simpa using hd) h₀
    rw [Row.swap_mid] at hB
    change (z ≤ backward l a r → z - p - a.v ≤ hval) ∧
      (backward l a r ≤ z → -hval ≤ z - p + a.u) at hB
    change (p ≤ forward l a r → _) ∧ (forward l a r ≤ p → _) at hA
    cases bf <;> cases bg <;> try contradiction
    · have h₃ := hA.2 hF
      have h₄ := hB.2 hG
      simp only [Row.step_up, Row.step_down, lt_abs] at h₁ h₂ ⊢
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> try exfalso; linarith
      rw [ind, ind, ite_eq_right (by linarith), ite_eq_left (by linarith)]
      simp [weight, hd]
    · have h₃ := hA.1 hF
      have h₄ := hB.1 hG
      simp only [Row.step_up, Row.step_down, lt_abs] at h₁ h₂ ⊢
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> try exfalso; linarith
      rw [ind, ind, ite_eq_left (by linarith), ite_eq_right (by linarith)]
      simp [weight, hd]
  · have e : p + a.step bf > z ↔ p > z - a.step bg := by
      rw [lt_abs] at h₁ h₂
      unfold Row.size at hd
      cases bf <;> cases bg <;> simp only [Row.step_down, Row.step_up] at h₁ h₂ ⊢ <;>
        constructor <;> intro ha <;> rcases h₁ with h₁ | h₁ <;>
        rcases h₂ with h₂ | h₂ <;> linarith [a.hu, a.hv]
    simp [ind, weight, hd, e]

def Fwd (l : List Row) : List Row → ℝ → ℝ → ℝ → Prop
  | [], p, y, k => InStrip p ∧ y = p ∧ k = 0
  | a :: r, p, y, k => InStrip p ∧ ∃ b, Allows (forward l a r) p b ∧
      ∃ j, Fwd (l ++ [a]) r (p + a.step b) y j ∧ k = weight a b + j

def Bwd (l : List Row) : List Row → ℝ → ℝ → ℝ → Prop
  | [], p, y, k => InStrip p ∧ y = p ∧ k = 0
  | a :: r, p, y, k => InStrip p ∧ ∃ b, Allows (backward l a r) (p + a.step b) (!b) ∧
      ∃ j, Bwd (l ++ [a]) r (p + a.step b) y j ∧ k = weight a b + j

variable {l r rs : List Row} {x y p q k j : ℝ}

theorem Fwd.strip (h : Fwd l r p y k) : Strip r p y := by
  induction r generalizing l p k with
  | nil => obtain ⟨h, rfl, _⟩ := h; exact .nil h
  | cons a r ih =>
    obtain ⟨h, b, _, j, ht, _⟩ := h
    exact .cons h b (ih ht)

theorem Bwd.strip (h : Bwd l r p y k) : Strip r p y := by
  induction r generalizing l p k with
  | nil => obtain ⟨h, rfl, _⟩ := h; exact .nil h
  | cons a r ih =>
    obtain ⟨h, b, _, j, ht, _⟩ := h
    exact .cons h b (ih ht)

theorem exists_fwd (l : List Row) (hs : ∀ a ∈ r, a.size ≤ Nval) (h : InStrip p) :
    ∃ y k, Fwd l r p y k := by
  induction r generalizing l p with
  | nil => exact ⟨_, _, h, rfl, rfl⟩
  | cons a r ih =>
    obtain ⟨b, hb⟩ : ∃ b, Allows (forward l a r) p b := by
      rcases le_total p (forward l a r) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨y, j, ht⟩ := ih (l ++ [a]) (fun t ht => hs t (by simp [ht]))
      (legal_forward (hs a (by simp)) h hb)
    exact ⟨y, _, h, b, hb, j, ht, rfl⟩

theorem exists_bwd (l : List Row) (hs : ∀ a ∈ r, a.size ≤ Nval) (h : InStrip y) :
    ∃ p k, Bwd l r p y k := by
  induction r generalizing l with
  | nil => exact ⟨_, _, h, rfl, rfl⟩
  | cons a r ih =>
    obtain ⟨z, j, ht⟩ := ih (l ++ [a]) (fun t ht => hs t (by simp [ht]))
    obtain ⟨b, hb⟩ : ∃ b : Bool, Allows (backward l a r) z (!b) := by
      rcases le_total z (backward l a r) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    refine ⟨z - a.step b, _, legal_backward (hs a (by simp)) ht.strip.start hb, b, ?_,
      j, ?_, rfl⟩
    · simpa only [sub_add_cancel] using hb
    · simpa only [sub_add_cancel] using ht

theorem count (hn : Normalized rs) (hm : Missing rs) (ho : Reorder rs (l ++ r))
    (hp : Strip l x p) (hf : Fwd l r p y k) (hg : Bwd l r q (-x) j) :
    k - ind y (-x) = j - ind p q := by
  induction r generalizing l p q k j with
  | nil =>
    obtain ⟨_, rfl, rfl⟩ := hf
    obtain ⟨_, he, rfl⟩ := hg
    rw [he]
  | cons a r ih =>
    have nc := ho.noCheap hn.no_cheap_word
    have h₁ := join_gap nc hp hg.strip
    obtain ⟨_, bf, hf, k', ft, rfl⟩ := hf
    obtain ⟨_, bg, hg, j', gt, rfl⟩ := hg
    have ho' : Reorder rs ((l ++ [a]) ++ r) := by simpa using ho
    have hp' := hp.snoc (a := a) bf ft.strip.start
    have h₂ := join_gap (ho'.noCheap hn.no_cheap_word) hp' gt.strip
    have he := crossing hm ho hp gt.strip (by simpa using h₁) h₂ hf hg
    rw [add_sub_cancel_right] at he
    linarith [ih ho' hp' ft gt]

theorem count_identity (hn : Normalized rs) (hm : Missing rs) (ho : Reorder rs r)
    (hf : Fwd [] r x y k) (hg : Bwd [] r q (-x) j) :
    k - ind y (-x) = j + ind q x - 1 := by
  have hp := Run.nil hf.strip.start
  have he := count (l := []) (r := r) hn hm ho hp hf hg
  have hgap := join_gap (a := []) (b := r) (ho.noCheap hn.no_cheap_word) hp hg.strip
  rw [he]
  rcases lt_abs.mp hgap with h | h
  · rw [ind, ind, ite_eq_left (by linarith), ite_eq_right (by linarith)]
    ring
  · rw [ind, ind, ite_eq_right (by linarith), ite_eq_left (by linarith)]
    ring

theorem end_ne (hn : Normalized r) (hf : Fwd [] r x y k) : x + y ≠ 0 := by
  have h := join_gap (a := r) (b := []) (by simpa using hn.no_cheap_word)
    hf.strip (.nil hf.strip.start.neg)
  rw [sub_neg_eq_add] at h
  intro he
  rw [add_comm, he, abs_zero] at h
  linarith

theorem unique_count (hn : Normalized rs) (hm : Missing rs) (ho : Reorder rs r)
    (hf : Fwd [] r x y k) (hf' : Fwd [] r x p j) :
    k - ind y (-x) = j - ind p (-x) := by
  obtain ⟨q, i, hg⟩ := exists_bwd [] (fun a ha => ((ho.normalized hn).sizes a ha).2)
    hf.strip.start.neg
  exact (count_identity hn hm ho hf hg).trans (count_identity hn hm ho hf' hg).symm


def Level (l r : List Row) (p : ℝ → ℝ) (P : ℝ → Prop) (x : ℝ) : Prop :=
  ∃ y k, Fwd l r (p x) y k ∧
    ((0 ≤ x + y ∧ P (k - 1)) ∨ (x + y ≤ 0 ∧ P k))

private theorem closed_fixed (P : Prop) : IsClosed { _x : ℝ | P } := by
  by_cases h : P <;> simp [h]

private theorem closed_level (l r : List Row) (p : ℝ → ℝ) (hp : Continuous p) (P : ℝ → Prop) :
    IsClosed {x | Level l r p P x} := by
  induction r generalizing l p P with
  | nil =>
    have he : {x | Level l [] p P x} = {x | |p x| ≤ Hval} ∩
        (({x | 0 ≤ x + p x} ∩ { _x | P (0 - 1) }) ∪
          ({x | x + p x ≤ 0} ∩ { _x | P 0 })) := by
      ext x
      simp [Level, Fwd, InStrip, and_assoc, and_left_comm, and_comm]
    rw [he]
    exact (isClosed_le hp.abs continuous_const).inter
      (((isClosed_le continuous_const (continuous_id.add hp)).inter (closed_fixed _)).union
        ((isClosed_le (continuous_id.add hp) continuous_const).inter (closed_fixed _)))
  | cons a r ih =>
    let S (b : Bool) := {x | Allows (forward l a r) (p x) b} ∩
      {x | Level (l ++ [a]) r (fun z => p z + a.step b) (fun k => P (weight a b + k)) x}
    have hc (b : Bool) : IsClosed (S b) := by
      apply IsClosed.inter _ (ih _ _ (hp.add continuous_const) _)
      cases b
      · exact isClosed_le continuous_const hp
      · exact isClosed_le hp continuous_const
    have he : {x | Level l (a :: r) p P x} = {x | |p x| ≤ Hval} ∩ (S false ∪ S true) := by
      ext x
      constructor
      · rintro ⟨y, k, ⟨hs, b, ha, j, h, rfl⟩, ht⟩
        refine ⟨hs, ?_⟩
        have hb : x ∈ S b := ⟨ha, y, j, h, by simpa only [← add_sub_assoc] using ht⟩
        cases b
        · exact .inl hb
        · exact .inr hb
      · rintro ⟨hs, hx⟩
        obtain ⟨b, ha, y, j, h, ht⟩ : ∃ b, x ∈ S b := by
          rcases hx with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        exact ⟨y, _, ⟨hs, b, ha, j, h, rfl⟩, by simpa only [← add_sub_assoc] using ht⟩
    rw [he]
    exact (isClosed_le hp.abs continuous_const).inter ((hc false).union (hc true))

theorem level_iff (hn : Normalized r) (P : ℝ → Prop) :
    Level [] r id P x ↔ ∃ y k, Fwd [] r x y k ∧ P (k - ind y (-x)) := by
  unfold Level
  simp only [id_eq]
  apply exists_congr
  intro y
  apply exists_congr
  intro k
  apply and_congr_right
  intro hf
  rcases lt_or_gt_of_ne (end_ne hn hf) with h | h
  · simp [ind, show ¬y > -x by linarith, h.le, h.not_ge]
  · simp [ind, show y > -x by linarith, h.le, h.not_ge]

theorem constant_count (hn : Normalized rs) (hm : Missing rs) (ho : Reorder rs r)
    (hf : Fwd [] r x y k) (hf' : Fwd [] r p q j) :
    k - ind y (-x) = j - ind q (-p) := by
  let P (u : ℝ) := k - ind y (-x) = u
  let I := Set.Icc (-Hval) Hval
  have hr := ho.normalized hn
  by_contra hne
  have hcov : I ⊆ {t | Level [] r id P t} ∪ {t | Level [] r id (fun u => ¬P u) t} := by
    intro t ht
    obtain ⟨y', k', h⟩ := exists_fwd [] (fun a ha => (hr.sizes a ha).2)
      (show InStrip t from abs_le.mpr ht)
    by_cases e : P (k' - ind y' (-t))
    · exact .inl ((level_iff hr _).mpr ⟨_, _, h, e⟩)
    · exact .inr ((level_iff hr (fun u => ¬P u)).mpr ⟨_, _, h, e⟩)
  obtain ⟨t, _, h₁, h₂⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected I from isPreconnected_Icc) _ _
    (closed_level [] r id continuous_id P) (closed_level [] r id continuous_id _) hcov
    ⟨x, hf.strip.start.bounds, (level_iff hr _).mpr ⟨_, _, hf, rfl⟩⟩
    ⟨p, hf'.strip.start.bounds, (level_iff hr (fun u => ¬P u)).mpr ⟨_, _, hf', hne⟩⟩
  obtain ⟨y₁, k₁, f₁, e₁⟩ := (level_iff hr P).mp h₁
  obtain ⟨y₂, k₂, f₂, e₂⟩ := (level_iff hr (fun u => ¬P u)).mp h₂
  exact e₂ (Eq.mp (congrArg P (unique_count hn hm ho f₁ f₂)) e₁)

theorem wrap_shift (a : Row) (l r : List Row) :
    wrap (a :: l) r = wrap l (r ++ [a.swap]) := by simp [wrap]

theorem shift {a : Row} {b : Bool} (ha : a.size = Nval)
    (hf : Fwd (a :: l) r p y k) (hb : Allows (-a.mid) y b) :
    Fwd l (r ++ [a.swap]) p (y + a.swap.step b) (k + weight a.swap b) := by
  induction r generalizing l p k with
  | nil =>
    obtain ⟨hp, rfl, rfl⟩ := hf
    have he : ¬ exceptional a.swap := by simp [exceptional, ha]
    have ht : Allows (forward l a.swap []) y b := by
      simpa [forward, bias, he] using hb
    exact ⟨hp, b, ht, 0, ⟨legal_forward (by simp [ha]) hp ht, rfl, rfl⟩, by ring⟩
  | cons t r ih =>
    obtain ⟨hp, c, hc, i, hi, rfl⟩ := hf
    have he : forward (a :: l) t r = forward l t (r ++ [a.swap]) := by
      rw [forward, forward, wrap_shift]
    rw [he] at hc
    exact ⟨hp, c, hc, _, ih hi, by ring⟩

theorem tie_paths {a : Row} (hn : Normalized (a :: r)) (ha : a.size = Nval) (b : Bool) :
    ∃ y k p z j, Fwd [] (a :: r) a.mid y k ∧ Fwd [] (r ++ [a.swap]) p z j ∧
      j - ind z (-p) = k - ind y (-a.mid) + 1 - 2 * (if b then 1 else 0) := by
  have hc : InStrip a.mid := a.abs_mid.trans (by linarith)
  have he : ¬ exceptional a := by simp [exceptional, ha]
  have ht : Allows (forward [] a r) a.mid b := by cases b <;> simp [Allows, forward, bias, he]
  let p := a.mid + a.step b
  obtain ⟨y, i, hf⟩ := exists_fwd [a] (r := r)
    (fun t h => (hn.sizes t (by simp [h])).2) (legal_forward ha.le hc ht)
  have h₁ : Fwd [] (a :: r) a.mid y (weight a b + i) := ⟨hc, b, ht, _, hf, rfl⟩
  obtain ⟨c, hc', hwt⟩ : ∃ c, Allows (-a.mid) y c ∧ weight a.swap c = 1 - ind y (-a.mid) := by
    have hd : 2 * hval < a.size := by linarith
    by_cases h : y > -a.mid
    · exact ⟨false, h.le, by simp [weight, ind, h]⟩
    · exact ⟨true, le_of_not_gt h, by simp [weight, ind, h, hd]⟩
  have h₂ := shift (l := []) ha hf hc'
  have ho : Reorder (a :: r) (r ++ [a.swap]) := Reorder.skew (a := [a]) (b := r) .refl
  let z := y + a.swap.step c
  have hz : InStrip z := h₂.strip.2
  have hne : p + z ≠ 0 := end_ne (ho.normalized hn) h₂
  have hd : 2 * hval < a.size := by linarith
  have hbit : ind z (-p) = weight a b := by
    have bound := hz.bounds
    cases b
    · have ep : p = -Hval := by simp only [p, Row.mid, Row.step_down]; unfold Row.size at ha; linarith
      simp [ind, weight, show ¬ z > -p by linarith]
    · have ep : p = Hval := by simp only [p, Row.mid, Row.step_up]; unfold Row.size at ha; linarith
      have hz' : -p < z := by by_contra! hle; exact hne (by linarith)
      simp [ind, weight, hd, hz']
  refine ⟨y, _, p, z, _, h₁, h₂, ?_⟩
  rw [hbit, hwt]
  cases b <;> simp [weight, hd] <;> ring

theorem not_missing (hn : Normalized rs) : ¬ Missing rs := by
  intro hm
  obtain ⟨a, hmem, ha⟩ := hn.largest
  obtain ⟨l, r, he⟩ := List.append_of_mem hmem
  let t := r ++ l.map Row.swap
  have ho : Reorder rs (a :: t) := Reorder.skew (a := l) (b := a :: r) (he ▸ .refl)
  have ho' : Reorder rs (t ++ [a.swap]) := Reorder.skew (a := [a]) (b := t) ho
  obtain ⟨_, _, _, _, _, f₀, g₀, e₀⟩ := tie_paths (ho.normalized hn) ha false
  obtain ⟨_, _, _, _, _, f₁, g₁, e₁⟩ := tie_paths (ho.normalized hn) ha true
  simp only [Bool.false_eq_true, ite_false, ite_true] at e₀ e₁
  linarith [constant_count hn hm ho f₀ f₁, constant_count hn hm ho' g₀ g₁]

end Cuts

open Cuts in
theorem exists_two_references {rs : List Row} (hn : Normalized rs) :
    ∃ C : TwoRefContext, Reorder rs (C.body ++ [C.lastRow]) := by
  have h := not_missing hn
  unfold Missing at h
  push Not at h
  obtain ⟨body, a, ho, he, ⟨x, y, z, v, hp, hpx, hm, hmx, hpair⟩, _⟩ := h
  have hv := hm.2.bounds
  have hy := hp.2.bounds
  have eq : margin a = Qval + 1 - a.size / 2 := rfl
  have hf : margin a < 2 := by linarith [he.1]
  obtain ⟨P, h₀, h₁⟩ := StripPath.of_run hp
  obtain ⟨M, g₀, g₁⟩ := StripPath.of_run hm
  have hnear : |a.size / 2 - Qval| < 1 := by
    obtain ⟨h, h'⟩ := he
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨⟨body, a, ho.normalized hn, hnear, P, M, by rw [h₀]; exact hpx.trans_lt hf,
    by rw [g₀]; exact hmx.trans_lt hf, by rw [h₁]; linarith, by rw [g₁]; linarith,
    by rw [h₁,g₁]; linarith⟩, ho⟩

end C95
