module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


@[expose] public section
noncomputable section

namespace C95.Ring

def SequenceBound (c : ℝ) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)| ≤ c

def load {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (e : Fin n) : ℝ :=
  ∑ i : Fin m, if s i ≤ e ∧ e < t i then u i else v i

variable {m n : ℕ}

private def splitSet (u v : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => 0 < u i ∧ 0 < v i

private theorem mem_split {u v : Fin m → ℝ} {i : Fin m} :
    i ∈ splitSet u v ↔ 0 < u i ∧ 0 < v i := by
  simp [splitSet]

private def crosses (s t : Fin m → Fin n) (i j : Fin m) : Prop :=
  (s i < s j ∧ s j < t i ∧ t i < t j) ∨ (s j < s i ∧ s i < t j ∧ t j < t i)

private def shift (s t : Fin m → Fin n) (e : Fin n) (i : Fin m) (d : ℝ) : ℝ :=
  if s i ≤ e ∧ e < t i then d else -d

private theorem load_difference (s t : Fin m → Fin n) (u v f : Fin m → ℝ) (e : Fin n) :
    load s t (fun i => u i + f i) (fun i => v i - f i) e - load s t u v e =
      ∑ i, shift s t e i (f i) := by
  unfold load
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : s i ≤ e ∧ e < t i <;> simp [shift, h]


private def directed (b : Bool) (d : ℝ) := if b then d else -d

private def capacity (b : Bool) (u v : ℝ) := if b then v else u

private theorem transfer {u v d : ℝ} (b : Bool) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (h : d ≤ capacity b u v) :
    0 ≤ u + directed b d ∧ 0 ≤ v - directed b d ∧
      (d = capacity b u v → u + directed b d = 0 ∨ v - directed b d = 0) := by
  cases b
  · change d ≤ u at h
    change 0 ≤ u + -d ∧ 0 ≤ v - -d ∧ (d = u → u + -d = 0 ∨ v - -d = 0)
    exact ⟨by linarith, by linarith, fun he => Or.inl (by linarith)⟩
  · change d ≤ v at h
    change 0 ≤ u + d ∧ 0 ≤ v - d ∧ (d = v → u + d = 0 ∨ v - d = 0)
    exact ⟨by linarith, by linarith, fun he => Or.inr (by linarith)⟩

private theorem directions {s t : Fin m → Fin n} {i j : Fin m} (h : ¬ crosses s t i j) :
    ∃ a b : Bool, ∀ (e : Fin n) (d : ℝ), 0 ≤ d →
      shift s t e i (directed a d) + shift s t e j (directed b d) ≤ 0 := by
  unfold crosses at h
  by_cases sep : t i ≤ s j ∨ t j ≤ s i
  · refine ⟨true, true, ?_⟩
    intro e d hd
    simp only [shift, directed, ite_true]
    split_ifs <;> first | omega | linarith
  by_cases sub : s i ≤ s j ∧ t j ≤ t i
  · refine ⟨false, true, ?_⟩
    intro e d hd
    simp only [shift, directed, Bool.false_eq_true, ite_false, ite_true]
    split_ifs <;> first | omega | linarith
  have sub' : s j ≤ s i ∧ t i ≤ t j := by omega
  refine ⟨true, false, ?_⟩
  intro e d hd
  simp only [shift, directed, Bool.false_eq_true, ite_false, ite_true]
  split_ifs <;> first | omega | linarith

private theorem two_support {i j : Fin m} (hne : i ≠ j) (g : Fin m → ℝ)
    (h : ∀ l, l ≠ i → l ≠ j → g l = 0) : ∑ l, g l = g i + g j := by
  have eq : ∑ l ∈ ({i, j} : Finset (Fin m)), g l = ∑ l, g l := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    exact h l (fun hi => hnot (Or.inl hi)) (fun hj => hnot (Or.inr hj))
  rw [← eq, Finset.sum_pair hne]

private def dominates (s t : Fin m → Fin n) (u v a b : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, a i + b i = u i + v i) ∧
    ∀ e, load s t a b e ≤ load s t u v e

private theorem uncross {s t : Fin m → Fin n} {u v : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {i j : Fin m} (hi : i ∈ splitSet u v) (hj : j ∈ splitSet u v)
    (hne : i ≠ j) (h : ¬ crosses s t i j) :
    ∃ a b : Fin m → ℝ, dominates s t u v a b ∧ (splitSet a b).card < (splitSet u v).card := by
  obtain ⟨p, q, hedge⟩ := directions h
  let x := capacity p (u i) (v i)
  let y := capacity q (u j) (v j)
  let d := min x y
  have hd : 0 ≤ d := by
    apply le_min
    · unfold x capacity
      split <;> first | exact hu _ | exact hv _
    · unfold y capacity
      split <;> first | exact hu _ | exact hv _
  let f (l : Fin m) := if l = i then directed p d else if l = j then directed q d else 0
  have fi : f i = directed p d := by simp [f]
  have fj : f j = directed q d := by simp [f, hne.symm]
  have other (l : Fin m) (li : l ≠ i) (lj : l ≠ j) : f l = 0 := by simp [f, li, lj]
  let a (l : Fin m) := u l + f l
  let b (l : Fin m) := v l - f l
  have at_i : 0 ≤ a i ∧ 0 ≤ b i ∧ (d = x → a i = 0 ∨ b i = 0) := by
    unfold a b
    rw [fi]
    exact transfer p (hu i) (hv i) hd (min_le_left x y)
  have at_j : 0 ≤ a j ∧ 0 ≤ b j ∧ (d = y → a j = 0 ∨ b j = 0) := by
    unfold a b
    rw [fj]
    exact transfer q (hu j) (hv j) hd (min_le_right x y)
  have nonneg (l : Fin m) : 0 ≤ a l ∧ 0 ≤ b l := by
    by_cases li : l = i
    · subst l
      exact ⟨at_i.1, at_i.2.1⟩
    by_cases lj : l = j
    · subst l
      exact ⟨at_j.1, at_j.2.1⟩
    simpa [a, b, other l li lj] using And.intro (hu l) (hv l)
  refine ⟨a, b, ⟨fun l => (nonneg l).1, fun l => (nonneg l).2, ?_, ?_⟩, ?_⟩
  · intro l
    unfold a b
    ring
  · intro e
    apply sub_nonpos.mp
    unfold a b
    rw [load_difference, two_support hne _ (by
      intro l li lj
      simp [other l li lj, shift]), fi, fj]
    exact hedge e d hd
  · have sub : splitSet a b ⊆ splitSet u v := by
      intro l hl
      by_cases li : l = i
      · exact li.symm ▸ hi
      by_cases lj : l = j
      · exact lj.symm ▸ hj
      rw [mem_split] at hl ⊢
      simpa [a, b, other l li lj] using hl
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset sub).mpr
    rcases le_total x y with hxy | hyx
    · refine ⟨i, hi, ?_⟩
      rw [mem_split]
      intro pos
      rcases at_i.2.2 (min_eq_left hxy) with h0 | h0 <;> linarith
    · refine ⟨j, hj, ?_⟩
      rw [mem_split]
      intro pos
      rcases at_j.2.2 (min_eq_right hyx) with h0 | h0 <;> linarith

private theorem crossed_reduction (s t : Fin m → Fin n) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∃ a b : Fin m → ℝ, dominates s t u v a b ∧
      ∀ i ∈ splitSet a b, ∀ j ∈ splitSet a b, i ≠ j → crosses s t i j := by
  classical
  let P (d : ℕ) := ∃ a b : Fin m → ℝ, dominates s t u v a b ∧ (splitSet a b).card = d
  have ex : ∃ d, P d := ⟨_, u, v, ⟨hu, hv, fun _ => rfl, fun _ => le_rfl⟩, rfl⟩
  obtain ⟨a, b, hab, hcard⟩ := Nat.find_spec ex
  refine ⟨a, b, hab, ?_⟩
  intro i hi j hj hne
  by_contra bad
  obtain ⟨f, g, ⟨hf, hg, hsum, hload⟩, small⟩ := uncross hab.1 hab.2.1 hi hj hne bad
  have better : P (splitSet f g).card := by
    refine ⟨f, g, ⟨hf, hg, ?_, ?_⟩, rfl⟩
    · exact fun l => (hsum l).trans (hab.2.2.1 l)
    · exact fun e => le_trans (hload e) (hab.2.2.2 e)
  exact (Nat.not_lt_of_ge (Nat.find_min' ex better)) (hcard ▸ small)


private def pairwiseCrossed (s t : Fin m → Fin n) (A : Finset (Fin m)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → crosses s t i j

private theorem unique_start {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (cross : pairwiseCrossed s t A) {i j : Fin m} (hi : i ∈ A) (hj : j ∈ A)
    (eq : s i = s j) : i = j := by
  by_contra ne
  have h := cross i hi j hj ne
  unfold crosses at h
  omega

private theorem edge_cut {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (hst : ∀ i, s i < t i) (cross : pairwiseCrossed s t A) (e : Fin n) :
    ∃ k : Fin (n + 1),
      (∀ i ∈ A, (s i ≤ e ∧ e < t i) ↔ (s i).val < k.val) ∨
      (∀ i ∈ A, (s i ≤ e ∧ e < t i) ↔ k.val ≤ (s i).val) := by
  let ended := A.filter (fun i => t i ≤ e)
  by_cases ex : ended.Nonempty
  · obtain ⟨j, hj, hlast⟩ := ended.exists_max_image s ex
    obtain ⟨hjA, hjt⟩ := Finset.mem_filter.mp hj
    refine ⟨⟨(s j).val + 1, by omega⟩, Or.inr ?_⟩
    intro i hi
    change (s i ≤ e ∧ e < t i) ↔ (s j).val + 1 ≤ (s i).val
    have started : s i ≤ e := by
      by_cases eq : i = j
      · subst i
        exact le_trans (hst j).le hjt
      have hpos := cross i hi j hjA eq
      unfold crosses at hpos
      omega
    rw [and_iff_right started]
    by_cases h : t i ≤ e
    · have hle := hlast i (Finset.mem_filter.mpr ⟨hi, h⟩)
      omega
    have ne : i ≠ j := by
      intro he
      exact h (he.symm ▸ hjt)
    have hpos := cross i hi j hjA ne
    unfold crosses at hpos
    omega
  · refine ⟨⟨e.val + 1, by omega⟩, Or.inl ?_⟩
    intro i hi
    have h : ¬ t i ≤ e := fun ht => ex ⟨i, Finset.mem_filter.mpr ⟨hi, ht⟩⟩
    change (s i ≤ e ∧ e < t i) ↔ (s i).val < e.val + 1
    omega

private theorem scaled_sequence {c : ℝ} (hc : 0 ≤ c) (hseq : SequenceBound c)
    (u v : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ D) :
    ∃ z : Fin n → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (n + 1),
        |(∑ i : Fin n with i.1 < k.1, z i) - (∑ i : Fin n with k.1 ≤ i.1, z i)| ≤ c * D := by
  rcases eq_or_lt_of_le hD with zero | pos
  · refine ⟨fun _ => 0, fun i => Or.inl ?_, ?_⟩
    · linarith [hu i, hv i, hcap i]
    · intro k
      simpa using mul_nonneg hc hD
  obtain ⟨w, hw, score⟩ := hseq n (fun i => u i / D) (fun i => v i / D)
    (fun i => div_nonneg (hu i) hD) (fun i => div_nonneg (hv i) hD)
    (fun i => by rw [← add_div]; exact (div_le_one pos).mpr (hcap i))
  refine ⟨fun i => D * w i, ?_, ?_⟩
  · intro i
    change D * w i = v i ∨ D * w i = -u i
    rcases hw i with h | h
    · exact Or.inl (by rw [h, mul_div_cancel₀ _ pos.ne'])
    · exact Or.inr (by rw [h, mul_neg, mul_div_cancel₀ _ pos.ne'])
  · intro k
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hD, mul_comm c D]
    exact mul_le_mul_of_nonneg_left (score k) hD


private def slot (s : Fin m → Fin n) (A : Finset (Fin m)) (u : Fin m → ℝ) (x : Fin n) : ℝ :=
  ∑ i ∈ A with s i = x, u i

private theorem slot_used {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (cross : pairwiseCrossed s t A) (u : Fin m → ℝ) {i : Fin m} (hi : i ∈ A) :
    slot s A u (s i) = u i := by
  unfold slot
  apply Finset.sum_eq_single i
  · intro j hj ne
    obtain ⟨hjA, he⟩ := Finset.mem_filter.mp hj
    exact (ne (unique_start cross hjA hi he)).elim
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨hi, rfl⟩)).elim

private theorem slot_empty {s : Fin m → Fin n} {A : Finset (Fin m)}
    (u : Fin m → ℝ) {x : Fin n} (hx : ¬ ∃ i ∈ A, s i = x) : slot s A u x = 0 := by
  unfold slot
  apply Finset.sum_eq_zero
  intro i hi
  exact (hx ⟨i, Finset.mem_filter.mp hi⟩).elim

private theorem slot_sequence {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (cross : pairwiseCrossed s t A) {c : ℝ} (hc : 0 ≤ c) (hseq : SequenceBound c)
    (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ D) :
    ∃ z : Fin n → ℝ, (∀ i ∈ A, z (s i) = v i ∨ z (s i) = -u i) ∧
      (∀ x, (¬ ∃ i ∈ A, s i = x) → z x = 0) ∧
      ∀ k : Fin (n + 1),
        |(∑ x : Fin n with x.1 < k.1, z x) - (∑ x : Fin n with k.1 ≤ x.1, z x)| ≤ c * D := by
  have ok (x : Fin n) :
      0 ≤ slot s A u x ∧ 0 ≤ slot s A v x ∧ slot s A u x + slot s A v x ≤ D := by
    by_cases active : ∃ i ∈ A, s i = x
    · obtain ⟨i, hi, rfl⟩ := active
      rw [slot_used cross u hi, slot_used cross v hi]
      exact ⟨hu i, hv i, hcap i⟩
    · rw [slot_empty u active, slot_empty v active, zero_add]
      exact ⟨le_rfl, le_rfl, hD⟩
  obtain ⟨z, choices, cuts⟩ := scaled_sequence hc hseq (slot s A u) (slot s A v) D hD
    (fun x => (ok x).1) (fun x => (ok x).2.1) (fun x => (ok x).2.2)
  refine ⟨z, ?_, ?_, cuts⟩
  · intro i hi
    simpa only [slot_used cross u hi, slot_used cross v hi] using choices (s i)
  · intro x hx
    simpa [slot_empty u hx, slot_empty v hx] using choices x

private theorem slot_sum {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (cross : pairwiseCrossed s t A) (z : Fin n → ℝ)
    (empty : ∀ x, (¬ ∃ i ∈ A, s i = x) → z x = 0) (k : Fin (n + 1)) :
    (∑ i ∈ A, if (s i).val < k.val then z (s i) else -z (s i)) =
      (∑ x : Fin n with x.val < k.val, z x) - (∑ x : Fin n with k.val ≤ x.val, z x) := by
  let g (x : Fin n) := if x.val < k.val then z x else -z x
  calc
    ∑ i ∈ A, g (s i) = ∑ x, slot s A (fun i => g (s i)) x :=
      (Finset.sum_fiberwise A s (fun i => g (s i))).symm
    _ = ∑ x, g x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases active : ∃ i ∈ A, s i = x
      · obtain ⟨i, hi, rfl⟩ := active
        exact slot_used cross _ hi
      · rw [slot_empty _ active]
        simp [g, empty x active]
    _ = _ := by
      unfold g
      rw [Finset.sum_ite, Finset.sum_neg_distrib, sub_eq_add_neg]
      simp only [not_lt]

private theorem edge_score {s t : Fin m → Fin n} {A : Finset (Fin m)}
    (hst : ∀ i, s i < t i) (cross : pairwiseCrossed s t A) (z : Fin n → ℝ)
    (empty : ∀ x, (¬ ∃ i ∈ A, s i = x) → z x = 0)
    {C : ℝ} (cuts : ∀ k : Fin (n + 1),
      |(∑ x : Fin n with x.val < k.val, z x) - (∑ x : Fin n with k.val ≤ x.val, z x)| ≤ C)
    (e : Fin n) : |∑ i ∈ A, shift s t e i (z (s i))| ≤ C := by
  obtain ⟨k, alternative⟩ := edge_cut hst cross e
  have score := cuts k
  rw [← slot_sum cross z empty k] at score
  rcases alternative with pre | suf
  · have eq : (∑ i ∈ A, shift s t e i (z (s i))) =
        ∑ i ∈ A, if (s i).val < k.val then z (s i) else -z (s i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [shift, pre i hi]
    exact eq.symm ▸ score
  · have eq : -(∑ i ∈ A, shift s t e i (z (s i))) =
        ∑ i ∈ A, if (s i).val < k.val then z (s i) else -z (s i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : (s i).val < k.val
      · simp [shift, suf i hi, h, not_le_of_gt h]
      · simp [shift, suf i hi, h, le_of_not_gt h]
    rw [← eq, abs_neg] at score
    exact score


theorem roundRouting {c : ℝ} (hc : 0 ≤ c) (hseq : SequenceBound c)
    {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e, load s t a b e ≤ load s t u v e + c * D := by
  obtain ⟨a, b, ⟨ha, hb, same, improve⟩, cross⟩ := crossed_reduction s t u v hu hv
  have cap (i : Fin m) : a i + b i ≤ D := (same i).trans_le (hcap i)
  obtain ⟨z, allowed, empty, cuts⟩ :=
    slot_sequence (s := s) (t := t) (A := splitSet a b) cross hc hseq a b D hD ha hb cap
  let f (i : Fin m) := if i ∈ splitSet a b then z (s i) else 0
  have choice (i : Fin m) : f i = b i ∨ f i = -a i := by
    by_cases hi : i ∈ splitSet a b
    · simpa only [f, hi, ite_true] using allowed i hi
    · simp only [f, hi, ite_false]
      rw [mem_split] at hi
      by_cases h : 0 < a i
      · exact Or.inl (le_antisymm (hb i) (le_of_not_gt (fun pos => hi ⟨h, pos⟩)))
      · have ha0 : a i = 0 := le_antisymm (le_of_not_gt h) (ha i)
        exact Or.inr (by rw [ha0, neg_zero])
  have legal (i : Fin m) :
      0 ≤ a i + f i ∧ 0 ≤ b i - f i ∧ (a i + f i = 0 ∨ b i - f i = 0) := by
    rcases choice i with eq | eq
    · rw [eq, sub_self]
      exact ⟨add_nonneg (ha i) (hb i), le_rfl, Or.inr rfl⟩
    · rw [eq, add_neg_cancel, sub_neg_eq_add]
      exact ⟨le_rfl, add_nonneg (hb i) (ha i), Or.inl rfl⟩
  refine ⟨fun i => a i + f i, fun i => b i - f i, fun i => (legal i).1,
    fun i => (legal i).2.1, ?_, fun i => (legal i).2.2, ?_⟩
  · intro i
    linarith [same i]
  · intro e
    have score := edge_score (s := s) (t := t) (A := splitSet a b)
      hst cross z empty cuts e
    have changeSum : (∑ i, shift s t e i (f i)) =
        ∑ i ∈ splitSet a b, shift s t e i (z (s i)) := by
      calc
        ∑ i, shift s t e i (f i) = ∑ i ∈ splitSet a b, shift s t e i (f i) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          simp [f, hi, shift]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [f, hi]
    have delta := load_difference s t a b f e
    rw [changeSum] at delta
    linarith only [delta, (abs_le.mp score).2, improve e]

end C95.Ring
