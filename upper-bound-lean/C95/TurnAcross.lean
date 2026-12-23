module

public import C95.TurnLift
public import C95.TurnSpan

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.RowMark
open Turn
variable {C : TwoRefContext} (R : C.RowMark)

def SafeHalf (s : ℝ) : Prop := s = 2 ∨ s = Qval - 2 ∨ (3 ≤ s ∧ s ≤ Qval - 3)

theorem safeHalf_lab_pos (i : ℤ) (h : 0 < lab i) : SafeHalf (lab i) := by
  have hm := (lab_mesh i).1
  have hz : 2 ≤ g (i % 84) ∧ g (i % 84) ≤ 43 := by
    have a : (2 : ℝ) ≤ (g (i % 84) : ℝ) ∧ (g (i % 84) : ℝ) ≤ 43 := by
      unfold Label Qval at hm; unfold lab at hm h; rw [abs_of_pos h] at hm; norm_num at hm; exact hm
    exact ⟨by exact_mod_cast a.1, by exact_mod_cast a.2⟩
  unfold SafeHalf lab Qval
  rcases (show g (i % 84) = 2 ∨ g (i % 84) = 43 ∨ (3 ≤ g (i % 84) ∧ g (i % 84) ≤ 42) by omega) with
    e | e | ⟨e1, e2⟩
  · left; exact_mod_cast e
  · right; left; norm_num; exact_mod_cast e
  · right; right; norm_num; exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

theorem safeHalf_lab_neg (i : ℤ) (h : lab i < 0) : SafeHalf (lab i + Qval) := by
  have hm := (lab_mesh i).1
  have hz : -43 ≤ g (i % 84) ∧ g (i % 84) ≤ -2 := by
    have a : (-43 : ℝ) ≤ (g (i % 84) : ℝ) ∧ (g (i % 84) : ℝ) ≤ -2 := by
      unfold Label Qval at hm; unfold lab at hm h; rw [abs_of_neg h] at hm; norm_num at hm; constructor <;> linarith
    exact ⟨by exact_mod_cast a.1, by exact_mod_cast a.2⟩
  unfold SafeHalf lab Qval
  rcases (show g (i % 84) = -43 ∨ g (i % 84) = -2 ∨ (-42 ≤ g (i % 84) ∧ g (i % 84) ≤ -3) by omega) with
    e | e | ⟨e1, e2⟩
  · left
    have h1 : (g (i % 84) : ℝ) = -43 := by exact_mod_cast e
    linarith
  · right; left
    have h1 : (g (i % 84) : ℝ) = -2 := by exact_mod_cast e
    linarith
  · right; right
    have h1 : (-42 : ℝ) ≤ (g (i % 84) : ℝ) := by exact_mod_cast e1
    have h2 : (g (i % 84) : ℝ) ≤ -3 := by exact_mod_cast e2
    constructor <;> linarith

theorem mixed_forward (hp : R.markSign = 1) {s t : ℝ}
    (hs : Half s) (ht : Half t) (hs' : SafeHalf s) (ht' : SafeHalf t) (h : s ≤ t) :
    R.F s - R.G t < W R.row / 2 ∧ R.G s - R.F t < W R.row / 2 := by
  by_cases small : t - s ≤ 19
  · have a := R.nearby (.full hs) (.full ht)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    have b := R.nearby (.full ht) (.full hs)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le] at a
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le] at b
    norm_num [W, liftErr, loss] at a b ⊢
    constructor <;> linarith
  have a : |s - 2| = s - 2 := abs_of_nonneg (sub_nonneg.mpr hs.1.1)
  have b : |Qval - 2 - t| = Qval - 2 - t := abs_of_nonneg (sub_nonneg.mpr ht.1.2)
  obtain ⟨p, hm⟩ := R.strong_full
  rw [hp, one_mul] at hm
  simp only [W]
  have hsep : 19 < t - s := lt_of_not_ge small
  have hk := R.k_le
  have st := hs.1
  have tu := ht.1
  have u10 : Half 10 := ⟨by norm_num [Qval], by simpa using OnMesh.int 10⟩
  have u35 : Half 35 := ⟨by norm_num [Qval], by simpa using OnMesh.int 35⟩
  have upper₁ : R.F s - R.F 2 ≤ 24 + k R.row ∨ R.F s - R.F 2 ≤ 4 + s + k R.row ∨
      (s ≤ 13 ∧ R.F s - R.F 2 ≤ 6 + s + k R.row) := by
    have u := R.pivot4 Half.left u10 (by norm_num [Qval]) (by norm_num) (by norm_num)
    norm_num at u
    rcases le_total s 10 with e | e
    · have v := R.pivot4 hs u10 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonpos (by linarith : s - 10 ≤ 0)] at v
      left; norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
    rcases le_total s 13 with e' | e'
    · have v := R.pivot4 hs u10 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ s - 10)] at v
      right; right; refine ⟨e', ?_⟩
      norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
    · have v := R.pivot2 hs u10 (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ s - 10)] at v
      right; left; norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
  have upper₂ : R.G (Qval - 2) - R.G t ≤ 24 + k R.row ∨ R.G (Qval - 2) - R.G t ≤ 49 - t + k R.row ∨
      (32 ≤ t ∧ R.G (Qval - 2) - R.G t ≤ 51 - t + k R.row) := by
    have u := R.pivot4 u35 Half.right (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
    rw [abs_of_nonpos (by norm_num [Qval] : (35 : ℝ) - (Qval - 2) ≤ 0)] at u
    rcases le_total 35 t with e | e
    · have v := R.pivot4 u35 ht (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonpos (by linarith : 35 - t ≤ 0)] at v
      left; norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
    rcases le_total 32 t with e' | e'
    · have v := R.pivot4 u35 ht (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ 35 - t)] at v
      right; right; refine ⟨e', ?_⟩
      norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
    · have v := R.pivot2 u35 ht (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ 35 - t)] at v
      right; left; norm_num [Qval] at u v ⊢; linarith [abs_le.mp u, abs_le.mp v, st.1, tu.2]
  constructor
  · cases p <;> simp only [inc, lift, Bool.false_eq_true, ite_false, ite_true] at hm
    · by_cases h₁ : 3 ≤ s - 2
      · by_cases hs23 : s ≤ 23
        · have x := R.pivot2 hs Half.left h₁ (by rw [a]; linarith)
          rw [a] at x
          rcases le_total 41 t with w | w
          · have e := R.end_substep_G ht Half.right (by linarith) (by linarith) (K := 80) (.inl le_rfl)
            have hth := C.threshold_le
            norm_num [Qval, Hval, Tval, abs_le] at e hth hm x st tu ⊢; linarith only [x.2, e.2, hth, hm, hs23, st, tu]
          have h41 : Half 41 := ⟨by norm_num [Qval], trivial⟩
          have v := R.pivot6 h41 Half.right (by norm_num [Qval]) (by norm_num [Qval]) (by norm_num [Qval])
          have u := R.pivot6 h41 ht (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ 41 - t)] at u
          rw [abs_of_nonpos (by norm_num [Qval] : (41 : ℝ) - (Qval - 2) ≤ 0)] at v
          norm_num [Qval, Hval, Tval, abs_le] at u v hm x hk ⊢; linarith only [x.2, u.1, u.2, v.1, v.2, hm, hsep, hk]
        · have ht43 : t = Qval - 2 := by
            rcases ht' with rfl | rfl | ⟨_, h42⟩ <;> [linarith; rfl; linarith]
          have hs1 : Half (s - 1) := ⟨⟨by linarith, by linarith⟩, trivial⟩
          have e := R.end_substep_F hs1 hs (by linarith) (by linarith) (K := 83)
            (.inr (.inr ⟨by norm_num, by linarith, by linarith, by linarith⟩))
          have x := R.pivot2 hs1 Half.left (by linarith) (by rw [abs_le]; constructor <;> linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ s - 1 - 2)] at x
          have hth := C.threshold_le
          rw [ht43]
          norm_num [Qval, Hval, Tval, abs_le] at e hth hm x st tu ⊢
          linarith only [e.2, x.2, hth, hm, hsep, tu]
      have x := R.nearby (.full hs) (.full .left) (by linarith)
      rw [a, abs_le] at x
      simp only [liftErr, loss, Bool.false_eq_true, ite_false] at x
      rcases upper₂ with u | u | ⟨ut, u⟩ <;> norm_num [Qval, Hval, Tval] at * <;> linarith
    by_cases h₂ : 3 ≤ Qval - 2 - t
    · by_cases ht22 : 22 ≤ t
      · have x := R.pivot2 Half.right ht h₂ (by rw [b]; linarith)
        rw [b] at x
        rcases le_total s 4 with w | w
        · have e := R.end_substep_F Half.left hs (by linarith) (by linarith) (K := 80) (.inl le_rfl)
          have hth := C.threshold_le
          norm_num [Qval, Hval, Tval, abs_le] at e hth hm x st tu ⊢; linarith only [x.2, e.2, hth, hm, ht22, st, tu]
        have h4 : Half 4 := ⟨by norm_num [Qval], trivial⟩
        have v := R.pivot6 Half.left h4 (by norm_num [Qval]) (by norm_num) (by norm_num)
        have u := R.pivot6 hs h4 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ s - 4)] at u
        rw [abs_of_nonpos (by norm_num : (2 : ℝ) - 4 ≤ 0)] at v
        norm_num [Qval, Hval, Tval, abs_le] at u v hm x hk ⊢; linarith only [x.2, u.1, u.2, v.1, v.2, hm, hsep, hk]
      · have hs2 : s = 2 := by
          rcases hs' with rfl | rfl | ⟨h3, _⟩ <;> [rfl; linarith; linarith]
        have ht1 : Half (t + 1) := ⟨⟨by linarith, by linarith⟩, trivial⟩
        have e := R.end_substep_G ht ht1 (by linarith) (by linarith) (K := 83)
          (.inr (.inr ⟨by norm_num, by linarith, by linarith, by linarith⟩))
        have x := R.pivot2 Half.right ht1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ Qval - 2 - (t + 1))] at x
        have hth := C.threshold_le
        rw [hs2]
        norm_num [Qval, Hval, Tval, abs_le] at e hth hm x st tu ⊢
        linarith only [e.2, x.2, hth, hm, hsep, st]
    have x := R.nearby (.full .right) (.full ht) (by rw [b]; linarith)
    rw [b, abs_le] at x
    simp only [liftErr, loss, Bool.false_eq_true, ite_false] at x
    rcases upper₁ with u | u | ⟨us, u⟩ <;> norm_num [Qval, Hval, Tval] at * <;> linarith
  by_cases e : t - s ≤ 21
  · have x := R.pivot2 ht hs (by linarith) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ t - s)] at x
    linarith [abs_le.mp x]
  have he_gt : 21 < t - s := lt_of_not_ge e
  by_cases hs3 : s < 3
  · have hs2 : s = 2 := by
      rcases hs' with rfl | rfl | ⟨h3, _⟩ <;> [rfl; linarith; linarith]
    have hcb : R.G 2 - R.F (Qval - 2) + W R.row / 2 ≤ 58 := by
      have jw := R.jump_wrap.trans (min_le_right _ _)
      rw [show (-43 : ℝ) = 2 - Qval by norm_num [Qval],
        show (43 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right, hp, one_mul] at jw
      linarith [(abs_le.mp jw).2]
    have u32 : Half 32 := ⟨by norm_num [Qval], trivial⟩
    have h1 := R.pivot2 Half.right u32 (by norm_num [Qval]) (by norm_num [Qval])
    have h2 : |R.F t - R.G 32| ≤ 13 + k R.row / 2 := by
      rcases le_total t 35 with ht35 | ht35
      · have g := R.pivot4 ht u32 (by linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
        have hd : |t - 32| ≤ 9 := by rw [abs_le]; constructor <;> linarith
        linarith
      · have g := R.pivot2 ht u32 (by linarith) (by rw [abs_le]; constructor <;> linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ t - 32)] at g
        linarith
    have tr := abs_sub_le (R.F (Qval - 2)) (R.G 32) (R.F t)
    rw [abs_sub_comm (R.G 32) (R.F t)] at tr
    rw [hs2]
    norm_num [Qval, Hval, W] at hcb h1 tr ⊢
    linarith [abs_le.mp tr]
  by_cases hs21 : 21 < s
  · have ht43 : t = Qval - 2 := by
      rcases ht' with rfl | rfl | ⟨_, h42⟩ <;> [linarith; rfl; linarith]
    have hcb : R.G 2 - R.F (Qval - 2) + W R.row / 2 ≤ 58 := by
      have jw := R.jump_wrap.trans (min_le_right _ _)
      rw [show (-43 : ℝ) = 2 - Qval by norm_num [Qval],
        show (43 : ℝ) = Qval - 2 by norm_num [Qval], R.V_neg .left, R.V_pos .right, hp, one_mul] at jw
      linarith [(abs_le.mp jw).2]
    have u13 : Half 13 := ⟨by norm_num [Qval], trivial⟩
    have h1 := R.pivot2 u13 Half.left (by norm_num [Qval]) (by norm_num [Qval])
    have h2 := R.pivot4 u13 hs (by norm_num [Qval]) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have hd : |13 - s| ≤ 9 := by rw [abs_le]; constructor <;> linarith
    have tr := abs_sub_le (R.G s) (R.F 13) (R.G 2)
    rw [abs_sub_comm (R.G s) (R.F 13)] at tr
    rw [ht43]
    norm_num [Qval, Hval, W] at hcb h1 h2 tr ⊢
    linarith [abs_le.mp tr]
  have t₁ := R.nearby (.full .left) (.full hs) (by rw [abs_sub_comm, a]; linarith)
  have t₂ := R.nearby (.full ht) (.full .right) (by rw [abs_sub_comm, b]; linarith)
  rw [abs_sub_comm (2 : ℝ) s, a] at t₁
  rw [abs_sub_comm t (Qval - 2), b] at t₂
  simp only [liftErr, loss, Bool.false_eq_true, ite_false, abs_le] at t₁ t₂
  have edgeG : R.G s - R.G 2 ≤ s - 2 + k R.row + 8 ∨
      (s < 4 ∧ R.G s - R.G 2 ≤ s - 2 + k R.row + 10) := by
    by_cases h' : 4 ≤ s
    · have hp' : Half (s + 2) := ⟨by constructor <;> linarith [st, tu], trivial⟩
      have a' := R.pivot_margin hp' hs (by linarith) (by linarith [tu]) h'
      have b' := R.pivot2 hp' Half.left (by linarith) (by rw [abs_le]; constructor <;> linarith [tu])
      rw [abs_of_pos (by linarith : 0 < s + 2 - 2)] at b'
      left; norm_num [Qval, abs_le] at a' b' ⊢; linarith only [a', b']
    · have hp' : Half (s + 3) := ⟨by constructor <;> linarith [st, tu], trivial⟩
      have a' := R.pivot2 hp' hs (by linarith) (by rw [abs_le]; constructor <;> linarith)
      have b' := R.pivot2 hp' Half.left (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_pos (by linarith : 0 < s + 3 - s)] at a'
      rw [abs_of_pos (by linarith : 0 < s + 3 - 2)] at b'
      right; refine ⟨lt_of_not_ge h', ?_⟩
      norm_num [Qval, abs_le] at a' b' ⊢; linarith only [a', b']
  have edgeF : R.F (Qval - 2) - R.F t ≤ Qval - 2 - t + k R.row + 8 ∨
      (41 < t ∧ R.F (Qval - 2) - R.F t ≤ Qval - 2 - t + k R.row + 10) := by
    by_cases h' : t ≤ 41
    · have hp' : Half (t - 2) := ⟨by constructor <;> linarith [st, tu], trivial⟩
      have a' := R.pivot_margin ht hp' (by linarith) h' (by linarith [st])
      have b' := R.pivot2 Half.right hp' (by linarith) (by rw [abs_le]; constructor <;> linarith [st])
      rw [abs_of_pos (by linarith : 0 < Qval - 2 - (t - 2))] at b'
      left; norm_num [Qval, abs_le] at a' b' ⊢; linarith only [a', b']
    · have hp' : Half (t - 3) := ⟨by constructor <;> linarith [tu], trivial⟩
      have a' := R.pivot2 ht hp' (by linarith) (by rw [abs_le]; constructor <;> linarith)
      have b' := R.pivot2 Half.right hp' (by linarith) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_of_pos (by linarith : 0 < t - (t - 3))] at a'
      rw [abs_of_pos (by linarith : 0 < Qval - 2 - (t - 3))] at b'
      have v := abs_sub_le (R.F (Qval - 2)) (R.G (t - 3)) (R.F t)
      rw [abs_sub_comm (R.G _) (R.F t)] at v
      right; refine ⟨lt_of_not_ge h', ?_⟩
      norm_num [Qval] at a' b' v ⊢
      linarith [le_abs_self (R.F 43 - R.F t)]
  cases p <;> simp only [inc, lift, Bool.false_eq_true, ite_false, ite_true] at hm
  · rcases edgeG with g | ⟨hs4, g⟩
    · norm_num [Qval, Hval, Tval] at hm t₂ g hk ⊢
      linarith only [hm, t₂.1, g, hk, he_gt]
    by_cases ht35 : t ≤ 35
    · have t₂' := R.pivot4 ht Half.right (by linarith) (by norm_num [Qval])
        (by rw [abs_le]; constructor <;> linarith [st, tu])
      rw [abs_of_nonpos (by linarith [tu] : t - (Qval - 2) ≤ 0), abs_le] at t₂'
      norm_num [Qval, Hval, Tval] at hm t₂' g hk ⊢
      linarith only [hm, t₂'.1, g, hk, he_gt]
    · have ht35' : 35 < t := lt_of_not_ge ht35
      norm_num [Qval, Hval, Tval] at hm t₂ g hk ⊢
      linarith only [hm, t₂.1, g, hk, hs4, ht35']
  · rcases edgeF with g | ⟨ht41, g⟩
    · norm_num [Qval, Hval, Tval] at hm t₁ g hk ⊢
      linarith only [hm, t₁.1, g, hk, he_gt]
    by_cases hs10 : 10 ≤ s
    · have t₁' := R.pivot4 Half.left hs (by norm_num [Qval]) hs10
        (by rw [abs_le]; constructor <;> linarith [st, tu])
      rw [abs_of_nonpos (by linarith [st] : (2 : ℝ) - s ≤ 0), abs_le] at t₁'
      norm_num [Qval, Hval, Tval] at hm t₁' g hk ⊢
      linarith only [hm, t₁'.1, g, hk, he_gt]
    · have hs10' : s < 10 := lt_of_not_ge hs10
      norm_num [Qval, Hval, Tval] at hm t₁ g hk ⊢
      linarith only [hm, t₁.1, g, hk, ht41, hs10']

theorem beyond_except (hp : R.markSign = 1)
    {i j : ℤ} (lo : i + 42 ≤ j) (hi : j ≤ i + 81)
    (ht : i % 84 = 83 ∧ j = i + 43 → ¬ R.Wrapped true)
    (hf : i % 84 = 41 ∧ j = i + 43 → ¬ R.Wrapped false) :
    R.phase i < R.phase j := by
  have d := loc_far lo hi
  have ei := lab_unroll i
  have ej := lab_unroll j
  have hi₁ := abs_le.mp (lab_mesh i).1.2
  have hj₁ := abs_le.mp (lab_mesh j).1.2
  rw [phase, phase, VPeriod, VPeriod, hp, mul_one, mul_one]
  by_cases a : period j = period i
  · rw [a] at ej ⊢
    have h₁ := Half.of_neg (lab_mesh i) (by linarith)
    have h₂ := Half.of_pos (lab_mesh j) (by linarith)
    have e₁ := R.V_neg h₁
    rw [add_sub_cancel_right] at e₁
    rw [e₁, R.V_pos h₂, hp, one_mul]
    have r := (R.mixed_forward hp h₁ h₂ (safeHalf_lab_neg i (by linarith))
      (safeHalf_lab_pos j (by linarith)) (by linarith)).2
    linarith
  have a' : period j = period i + 1 := by unfold period at *; omega
  rw [a', Int.cast_add, Int.cast_one] at ej ⊢
  rw [add_mul, one_mul]
  rcases (lab_mesh i).1.cases with si | si
  · have h₁ := Half.of_pos (lab_mesh i) (by linarith)
    rw [R.V_pos h₁]
    rcases (lab_mesh j).1.cases with sj | sj
    · have h₂ := Half.of_pos (lab_mesh j) (by linarith)
      rw [R.V_pos h₂]
      by_cases h40 : lab i - lab j ≤ 40
      · have u := R.F_bound (.full h₁) (.full h₂)
          (.inl (by rw [abs_of_nonneg (show 0 ≤ lab i - lab j by linarith)]; exact h40))
        rw [abs_of_nonneg (show 0 ≤ lab i - lab j by linarith), abs_le] at u
        norm_num [liftErr, loss] at u
        unfold W
        linarith
      · have hsf1 := safeHalf_lab_pos i (by linarith)
        have hsf2 := safeHalf_lab_pos j (by linarith)
        have h43 : lab i = Qval - 2 := by
          rcases hsf1 with e | e | ⟨_, e⟩ <;> [linarith [h₂.1]; exact e; linarith [h₂.1]]
        have h2 : lab j = 2 := by
          rcases hsf2 with e | e | ⟨e, _⟩ <;> [exact e; linarith [h₁.1]; linarith [h₁.1]]
        have hi83 : i % 84 = 83 := by
          have hg : (g (i % 84) : ℝ) = 43 := by norm_num [lab, Qval] at h43; exact h43
          have hgi : g (i % 84) = 43 := by exact_mod_cast hg
          unfold g at hgi; omega
        have hj42 : j % 84 = 42 := by
          have hg : (g (j % 84) : ℝ) = 2 := by norm_num [lab] at h2; exact h2
          have hgi : g (j % 84) = 2 := by exact_mod_cast hg
          unfold g at hgi; omega
        have hji : j = i + 43 := by unfold period at a'; omega
        have hw := le_of_not_gt (ht ⟨hi83, hji⟩)
        rw [hp, one_mul] at hw
        change R.F (Qval - 2) - R.F 2 ≤ W R.row - R.gutter at hw
        have hsub : R.F (Qval - 2) < R.F 2 + W R.row := by linarith only [hw, R.gutter_pos]
        rw [h43, h2, show R.F 2 + ((period i : ℝ) * W R.row + W R.row) =
          (R.F 2 + W R.row) + (period i : ℝ) * W R.row by ring, add_lt_add_iff_right]
        exact hsub
    · have h₂ := Half.of_neg (lab_mesh j) (by linarith)
      have e₂ := R.V_neg h₂
      rw [add_sub_cancel_right] at e₂
      rw [e₂, hp, one_mul]
      have r := (R.mixed_forward hp h₁ h₂ (safeHalf_lab_pos i (by linarith))
        (safeHalf_lab_neg j (by linarith)) (by linarith)).1
      linarith
  · have h₁ := Half.of_neg (lab_mesh i) (by linarith)
    have h₂ := Half.of_neg (lab_mesh j) (by linarith)
    have e₁ := R.V_neg h₁
    have e₂ := R.V_neg h₂
    rw [add_sub_cancel_right] at e₁ e₂
    rw [e₁, e₂]
    by_cases h40 : lab i - lab j ≤ 40
    · have u := R.G_bound (.full h₁) (.full h₂)
        (.inl (by rw [add_sub_add_right_eq_sub, abs_of_nonneg (show 0 ≤ lab i - lab j by linarith)]; exact h40))
      rw [add_sub_add_right_eq_sub, abs_of_nonneg (show 0 ≤ lab i - lab j by linarith), abs_le] at u
      norm_num [liftErr, loss] at u
      unfold W
      linarith
    · have hsf1 := safeHalf_lab_neg i (by linarith)
      have hsf2 := safeHalf_lab_neg j (by linarith)
      have h43 : lab i + Qval = Qval - 2 := by
        rcases hsf1 with e | e | ⟨_, e⟩ <;> [linarith [h₂.1]; exact e; linarith [h₂.1]]
      have h2 : lab j + Qval = 2 := by
        rcases hsf2 with e | e | ⟨e, _⟩ <;> [exact e; linarith [h₁.1]; linarith [h₁.1]]
      have hi41 : i % 84 = 41 := by
        have hg : (g (i % 84) : ℝ) = -2 := by unfold lab Qval at h43; linarith
        have hgi : g (i % 84) = -2 := by exact_mod_cast hg
        unfold g at hgi; omega
      have hj0 : j % 84 = 0 := by
        have hg : (g (j % 84) : ℝ) = -43 := by unfold lab Qval at h2; linarith
        have hgi : g (j % 84) = -43 := by exact_mod_cast hg
        unfold g at hgi; omega
      have hji : j = i + 43 := by unfold period at a'; omega
      have hw := le_of_not_gt (hf ⟨hi41, hji⟩)
      rw [hp, one_mul] at hw
      change R.G (Qval - 2) - R.G 2 ≤ W R.row - R.gutter at hw
      have hsub : R.G (Qval - 2) < R.G 2 + W R.row := by linarith only [hw, R.gutter_pos]
      rw [h43, h2, show R.G 2 - R.markSign * W R.row / 2 + ((period i : ℝ) * W R.row + W R.row) =
        (R.G 2 + W R.row - R.markSign * W R.row / 2) + (period i : ℝ) * W R.row by ring,
        add_lt_add_iff_right, sub_lt_sub_iff_right]
      exact hsub

theorem beyond (hp : R.markSign = 1) (hnw : ¬ R.Wrapped true ∧ ¬ R.Wrapped false)
    {i j : ℤ} (lo : i + 42 ≤ j) (hi : j ≤ i + 81) :
    R.phase i < R.phase j :=
  R.beyond_except hp lo hi (fun _ => hnw.1) (fun _ => hnw.2)

theorem beyond_no43 (hp : R.markSign = 1)
    {i j : ℤ} (lo : i + 42 ≤ j) (hi : j ≤ i + 81) (hne : j ≠ i + 43) :
    R.phase i < R.phase j :=
  R.beyond_except hp lo hi (fun h => (hne h.2).elim) (fun h => (hne h.2).elim)

end C95.TwoRefContext.RowMark
