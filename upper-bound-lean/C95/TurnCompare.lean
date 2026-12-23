module

public import C95.TurnAlgebra
public import C95.TurnSuffix

@[expose] public section
noncomputable section

namespace C95.TwoRefContext.BlockContext
open Turn
variable {C : TwoRefContext} (B : C.BlockContext)

private theorem equal_ends {f : ℤ → ℝ} {i j : ℤ} (hij : i ≤ j)
    (h : ∀ m : ℤ, i ≤ m → m < j → f (m+1) = f m) :
    f j = f i := by
  suffices ∀ a : ℕ, i+(a:ℤ) ≤ j → f (i+(a:ℤ)) = f i by
    have e := this (j-i).toNat (by omega)
    rwa [show i + ((j-i).toNat : ℤ) = j by omega] at e
  intro a
  induction a with
  | zero => simp
  | succ n ih =>
    intro h'
    rw [Nat.cast_succ, ← add_assoc, h _ (by omega) (by omega)]
    exact ih (by omega)

theorem turn_half_contradiction_ends (hmarks : @GoodMarks C) {i : ℤ}
    {k d P : ℝ} {ℓ L : ℤ → ℝ}
    (hb : Bounds k d P)
    (hr : ∀ m, Rep k P (ℓ m) (L m))
    (hf : ∀ m, OwnFar (B.Z m) (ℓ m) d P k)
    (hL : 37 ≤ L i - L (i+42))
    (hg : ∀ j ≤ B.blockRows.length,
      39 < |B.trackPath (lab (i+42)) j - B.trackPath (lab i) j|)
    (hsh : B.sheet (i+42) = B.sheet i)
    (ht : Turn.J (B.Z (i+42)) (ℓ (i+42)) (L (i+42)) k d - 2 * B.Kt (i+42) =
      Turn.J (B.Z i) (ℓ i) (L i) k d - 2 * B.Kt i) : False := by
  obtain ⟨hu,h⟩ := B.forward_compare (lab_mesh (i+42)) (lab_mesh i)
    (fun j hj => by unfold hStar; linarith only [hg j hj])
  have hx := B.X_grows hmarks hsh
  change above (B.Z (i+42)) (B.Z i) - above (B.X (i+42)) (B.X i) =
    B.Kt (i+42) - B.Kt i at h
  have ho : above (B.X (i+42)) (B.X i) = 1 := ite_eq_left hx
  rw [ho] at h
  refine Turn.half_lower hb (hr i) (hr (i+42)) (B.Z_in i) (B.Z_in (i+42))
    (hf i) (hf (i+42)) hL (hg _ le_rfl) (hu _ le_rfl) ?_
  show _ = 2 * (above (B.Z (i+42)) (B.Z i) - 1)
  linarith only [h, ht]

theorem turn_half_contradiction (hmarks : @GoodMarks C) {i : ℤ}
    {k d P : ℝ} {ℓ L : ℤ → ℝ}
    (hb : Bounds k d P)
    (hr : ∀ m, Rep k P (ℓ m) (L m))
    (hf : ∀ m, OwnFar (B.Z m) (ℓ m) d P k)
    (hL : 37 ≤ L i - L (i+42))
    (hg : ∀ j ≤ B.blockRows.length,
      39 < |B.trackPath (lab (i+42)) j - B.trackPath (lab i) j|)
    (hn : ∀ m, i ≤ m → m < i+42 → B.sheet (m+1) = B.sheet m)
    (he : ∀ m, i ≤ m → m < i+42 →
      Turn.J (B.Z (m+1)) (ℓ (m+1)) (L (m+1)) k d - 2 * B.Kt (m+1) =
      Turn.J (B.Z m) (ℓ m) (L m) k d - 2 * B.Kt m) : False :=
  B.turn_half_contradiction_ends hmarks hb hr hf hL hg (B.sheet_constant (by omega) hn)
    (equal_ends (f := fun m => Turn.J (B.Z m) (ℓ m) (L m) k d - 2 * B.Kt m)
      (i := i) (j := i+42) (by omega) he)

end C95.TwoRefContext.BlockContext
