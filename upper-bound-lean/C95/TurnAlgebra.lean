module

public import C95.Defs

@[expose] public section
noncomputable section
namespace C95.Turn

def I (z y : ℝ) : ℝ := if y < z then 1 else 0

def cnt (z ℓ d : ℝ) : ℝ := I z ℓ + I z (ℓ - d)

def J (z ℓ L k d : ℝ) : ℝ := cnt z ℓ d + (ℓ - L) / (Hval + k)

def Bounds (k d P : ℝ) : Prop :=
  (0 ≤ k ∧ k ≤ 20) ∧ |d - Hval| ≤ 20 ∧ |P| ≤ k ∧ P ≤ d - Hval ∧ 7+k ≤ hFormal d ∧ d ≤ Hval+k

def Rep (k P ℓ L : ℝ) : Prop :=
  P ≤ ℓ ∧ ℓ ≤ P + (Hval + k) ∧ ∃ m : ℤ, ℓ - L = (m : ℝ) * (Hval + k)

def Far (z ℓ d : ℝ) : Prop :=
  (hFormal d) < |z - ℓ| ∧ (hFormal d) < |z - (ℓ - d)|

theorem test_cases {z y d : ℝ} (_hz : InStrip z) (h : (hFormal d) < |z - y|) :
    (I z y = 1 ∧ y + (hFormal d) < z) ∨
    (I z y = 0 ∧ z + (hFormal d) < y) := by
  have g := hFormal_min d
  rcases lt_abs.mp h with h | h
  · exact .inl ⟨ite_eq_left (by linarith : y < z), by linarith⟩
  · exact .inr ⟨ite_eq_right (by linarith : ¬ y < z), by linarith⟩

theorem I_integer (z y : ℝ) : ∃ i : ℤ, I z y = (i : ℝ) := by
  unfold I
  split
  · exact ⟨1, by rw [Int.cast_one]⟩
  · exact ⟨0, by rw [Int.cast_zero]⟩

theorem J_integer {k d P z ℓ L : ℝ} (hk : 0 ≤ k) (hr : Rep k P ℓ L) :
    ∃ i : ℤ, J z ℓ L k d = (i : ℝ) := by
  obtain ⟨m, hm⟩ := hr.2.2
  obtain ⟨a, ha⟩ := I_integer z ℓ
  obtain ⟨b, hb⟩ := I_integer z (ℓ - d)
  refine ⟨a + b + m, ?_⟩
  rw [J, cnt, ha, hb, hm, mul_div_cancel_right₀ _ (by linarith : Hval + k ≠ 0),
      Int.cast_add, Int.cast_add]

theorem J_cases {k d P z ℓ L : ℝ} (hb : Bounds k d P)
    (hz : InStrip z) (hf : Far z ℓ d) :
    (J z ℓ L k d * (Hval + k) + L = ℓ ∧ z + (hFormal d) < ℓ - d) ∨
    (J z ℓ L k d * (Hval + k) + L = ℓ + (Hval + k) ∧
       ℓ - d + (hFormal d) < z ∧ z + (hFormal d) < ℓ) ∨
    (J z ℓ L k d * (Hval + k) + L = ℓ + 2 * (Hval + k) ∧ ℓ + (hFormal d) < z) := by
  have hw : Hval + k ≠ 0 := by linarith only [hb.1.1]
  rw [J, add_mul, div_mul_cancel₀ _ hw, cnt]
  rcases test_cases hz hf.1 with ⟨a, u⟩ | ⟨a, u⟩ <;>
    rcases test_cases hz hf.2 with ⟨b, v⟩ | ⟨b, v⟩ <;> rw [a, b]
  · exact .inr (.inr ⟨by ring, u⟩)
  · linarith only [u, v, (abs_le.mp hb.2.1).1,hFormal_min d]
  · exact .inr (.inl ⟨by ring, v, u⟩)
  · exact .inl ⟨by ring, v⟩

def OneGuard (z ℓ₀ ℓ₁ d L₀ L₁ : ℝ) : Prop :=
  L₁-L₀ ≤ hFormal d ∧ (-hFormal d ≤ L₁-L₀ ∨
   ((z+(hFormal d) < ℓ₀-d → d-Hval+(L₀-L₁) < ℓ₀) ∧ (ℓ₁+(hFormal d) < z → ℓ₁ < Hval-(L₀-L₁))))

def Guard (z ℓ₀ ℓ₁ d L₀ L₁ : ℝ) : Prop :=
  ℓ₀-L₀ = ℓ₁-L₁ ∨ OneGuard z ℓ₀ ℓ₁ d L₀ L₁ ∨ OneGuard z ℓ₁ ℓ₀ d L₁ L₀

theorem J_one {k d P z ℓ₀ ℓ₁ L₀ L₁ : ℝ} (hb : Bounds k d P)
    (hr₀ : Rep k P ℓ₀ L₀) (hr₁ : Rep k P ℓ₁ L₁) (hz : InStrip z)
    (hf₀ : Far z ℓ₀ d) (hf₁ : Far z ℓ₁ d) (hL : |L₁ - L₀| ≤ 38)
    (guard : OneGuard z ℓ₀ ℓ₁ d L₀ L₁) :
    J z ℓ₁ L₁ k d = J z ℓ₀ L₀ k d := by
  have ⟨kl, ku⟩ := hb.1
  have ⟨pl, pu⟩ := abs_le.mp hb.2.2.1
  obtain ⟨hP,used,dmax⟩ := hb.2.2.2
  have gs := hFormal_min d
  have ⟨dl, du⟩ := abs_le.mp hb.2.1
  have ⟨zl, zu⟩ := hz.bounds
  have le₀ := hr₀.1
  have ue₀ := hr₀.2.1
  have le₁ := hr₁.1
  have ue₁ := hr₁.2.1
  have ⟨l, u⟩ := abs_le.mp hL
  have hk := hb.1.1
  have hw : 0 < Hval + k := by linarith only [hk]
  have u' := guard.1
  have gs := hFormal_min d
  have lo (b : z+(hFormal d) < ℓ₀-d) : d-Hval+ (L₀-L₁) < ℓ₀ := by
    rcases guard.2 with h|⟨g,_⟩
    · linarith
    linarith [g b]
  have hi (b : ℓ₁+(hFormal d) < z) : ℓ₁ < Hval-(L₀-L₁) := by
    rcases guard.2 with h|⟨_,g⟩
    · linarith
    linarith [g b]
  have hh : |J z ℓ₁ L₁ k d - J z ℓ₀ L₀ k d| < 1 := by
    apply lt_of_mul_lt_mul_right _ hw.le
    rw [← abs_of_pos hw, ← abs_mul, one_mul, abs_of_pos hw, sub_mul, abs_lt]
    rcases J_cases (L := L₀) hb hz hf₀ with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ <;>
      rcases J_cases (L := L₁) hb hz hf₁ with ⟨i, j⟩ | ⟨i, j, r⟩ | ⟨i, j⟩ <;>
      constructor <;> first | linarith | linarith [lo b] | linarith [hi j]
  obtain ⟨a,ha⟩ := J_integer (z := z) (d := d) hk hr₀
  obtain ⟨b,hb'⟩ := J_integer (z := z) (d := d) hk hr₁
  rw [ha,hb',← Int.cast_sub,abs_lt] at hh
  have lo : (-1:ℤ) < b - a := by exact_mod_cast hh.1
  have hi : b - a < (1:ℤ) := by exact_mod_cast hh.2
  rw [ha,hb',show b = a by omega]

theorem J_eq {k d P z ℓ₀ ℓ₁ L₀ L₁ : ℝ} (hb : Bounds k d P)
    (hr₀ : Rep k P ℓ₀ L₀) (hr₁ : Rep k P ℓ₁ L₁) (hz : InStrip z)
    (hf₀ : Far z ℓ₀ d) (hf₁ : Far z ℓ₁ d) (hL : |L₁ - L₀| ≤ 38)
    (guard : Guard z ℓ₀ ℓ₁ d L₀ L₁) :
    J z ℓ₁ L₁ k d = J z ℓ₀ L₀ k d := by
  rcases guard with same|pos|neg
  · have eq {p q : ℝ} (l : hFormal d < |z-p|) (h : hFormal d < |z-q|) (e : p-q=L₁-L₀) :
        I z p = I z q := by
      unfold I
      have g := hFormal_min d
      have step := abs_le.mp hL
      rcases lt_abs.mp l with a|a <;>rcases lt_abs.mp h with b|b <;>
        split <;> split <;> first | rfl | linarith
    rw [J,J,cnt,cnt,eq hf₁.1 hf₀.1 (by linarith),eq hf₁.2 hf₀.2 (by linarith),same]
  · exact J_one hb hr₀ hr₁ hz hf₀ hf₁ hL pos
  rw [abs_sub_comm] at hL
  exact (J_one hb hr₁ hr₀ hz hf₁ hf₀ hL neg).symm

theorem transport {k d P z₀ z₁ ℓ₀ ℓ₁ L₀ L₁ c ΔK : ℝ} (hb : Bounds k d P)
    (hr₀ : Rep k P ℓ₀ L₀) (hr₁ : Rep k P ℓ₁ L₁)
    (hz₀ : InStrip z₀) (hz₁ : InStrip z₁)
    (hf₀ : Far z₀ ℓ₀ d) (hf₁ : Far z₁ ℓ₁ d)
    (hL : |L₁ - L₀| ≤ 38) (hc : (c = ℓ₀ ∧ Guard z₁ ℓ₀ ℓ₁ d L₀ L₁) ∨ (c = ℓ₁ ∧ Guard z₀ ℓ₀ ℓ₁ d L₀ L₁))
    (hg₀ : Far z₀ c d) (hg₁ : Far z₁ c d)
    (hu : I z₁ c - I z₀ c = ΔK)
    (hd : I z₁ (c - d) - I z₀ (c - d) = ΔK) :
    J z₁ ℓ₁ L₁ k d - J z₀ ℓ₀ L₀ k d = 2 * ΔK := by
  rcases hc with ⟨rfl,g⟩ | ⟨rfl,g⟩
  · rw [J_eq hb hr₀ hr₁ hz₁ hg₁ hf₁ hL g]
    unfold J cnt
    linarith only [hu,hd]
  · rw [← J_eq hb hr₀ hr₁ hz₀ hf₀ hg₀ hL g]
    unfold J cnt
    linarith only [hu,hd]

def OwnFar (z ℓ d P k : ℝ) : Prop :=
  Far z ℓ d ∧
  (z+hFormal d<ℓ-d → ℓ ≤ P+(Hval+k)-37 → z < -51) ∧
  (ℓ+hFormal d<z → P+37 ≤ ℓ → 51 < z)
theorem OwnFar.ordinary {z ℓ d P k : ℝ} (h : OwnFar z ℓ d P k) : Far z ℓ d := h.1

theorem half_lower {k d P z₀ z₁ ℓ₀ ℓ₁ L₀ L₁ : ℝ} (hb : Bounds k d P)
    (hr₀ : Rep k P ℓ₀ L₀) (hr₁ : Rep k P ℓ₁ L₁)
    (hz₀ : InStrip z₀) (hz₁ : InStrip z₁)
    (hf₀ : OwnFar z₀ ℓ₀ d P k) (hf₁ : OwnFar z₁ ℓ₁ d P k)
    (hL : 37 ≤ L₀ - L₁) (hgap : 39 < |z₁ - z₀|) (hgu : |z₁ - z₀| < Nval - hStar)
    (hJ : J z₁ ℓ₁ L₁ k d - J z₀ ℓ₀ L₀ k d = 2 * (I z₁ z₀ - 1)) : False := by
  rw [abs_lt] at hgu
  unfold hStar at hgu
  have scaled := congrArg (fun a : ℝ => a * (Hval + k)) hJ
  rw [sub_mul] at scaled
  have ho : (I z₁ z₀ = 1 ∧ z₀ + 39 < z₁) ∨
      (I z₁ z₀ = 0 ∧ z₁ + 39 < z₀) := by
    rcases lt_abs.mp hgap with v | v
    · exact .inl ⟨ite_eq_left (by linarith : z₀ < z₁), by linarith⟩
    · exact .inr ⟨ite_eq_right (by linarith : ¬ z₀ < z₁), by linarith⟩
  have ⟨kl, ku⟩ := hb.1
  have ⟨pl, pu⟩ := abs_le.mp hb.2.2.1
  obtain ⟨hP,used,dmax⟩ := hb.2.2.2
  have gs := hFormal_min d
  have ⟨dl, du⟩ := abs_le.mp hb.2.1
  have ⟨zl₀, zu₀⟩ := hz₀.bounds
  have ⟨zl₁, zu₁⟩ := hz₁.bounds
  have ⟨le₀, ue₀, _⟩ := hr₀
  have ⟨le₁, ue₁, _⟩ := hr₁
  have low (b : z₁+hFormal d<ℓ₁-d) (a : ℓ₁ ≤ P+(Hval+k)-37) := hf₁.2.1 b a
  have high (b : ℓ₀+hFormal d<z₀) (a : P+37 ≤ ℓ₀) := hf₀.2.2 b a
  rcases J_cases (L := L₀) hb hz₀ hf₀.1 with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ <;>
    rcases J_cases (L := L₁) hb hz₁ hf₁.1 with ⟨i, j⟩ | ⟨i, j, r⟩ | ⟨i, j⟩ <;>
    rcases ho with ⟨ord, diff⟩ | ⟨ord, diff⟩ <;>
    rw [ord] at scaled <;> first | linarith | linarith [low j (by linarith)] | linarith [high b (by linarith)]

theorem half {k d P z₀ z₁ ℓ₀ ℓ₁ L₀ L₁ : ℝ} (hb : Bounds k d P)
    (hr₀ : Rep k P ℓ₀ L₀) (hr₁ : Rep k P ℓ₁ L₁)
    (hz₀ : InStrip z₀) (hz₁ : InStrip z₁)
    (hf₀ : OwnFar z₀ ℓ₀ d P k) (hf₁ : OwnFar z₁ ℓ₁ d P k)
    (hL : 37 ≤ L₀ - L₁) (_hU : L₀ - L₁ < Hval + k)
    (hgap : 39 < |z₁ - z₀|) (hgu : |z₁ - z₀| < Nval - hStar)
    (hJ : J z₁ ℓ₁ L₁ k d - J z₀ ℓ₀ L₀ k d = 2 * (I z₁ z₀ - 1)) : False :=
  half_lower hb hr₀ hr₁ hz₀ hz₁ hf₀ hf₁ hL hgap hgu hJ

end C95.Turn
