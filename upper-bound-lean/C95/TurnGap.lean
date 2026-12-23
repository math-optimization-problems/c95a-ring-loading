module


public import C95.TurnWalk


@[expose] public section
noncomputable section

namespace C95.TwoRefContext

def Middle (t u : ℝ) : Prop := 7 ≤ |t| ∧ |t| ≤ 38 ∧ 7 ≤ |u| ∧ |u| ≤ 38

def CheapEdge (C : TwoRefContext) (t u : ℝ) : Prop :=
  (3 ≤ min |t| |u| ∧ max |t| |u| ≤ 42) ∨
  (max |t| |u| ≤ 4 ∧ C.A (-t) ≤ 2 ∧ C.A (-u) ≤ 2) ∨
  (41 ≤ min |t| |u| ∧ C.A t ≤ 2 ∧ C.A u ≤ 2)

open Classical in
def edgeBudget (C : TwoRefContext) (t u : ℝ) : ℝ :=
  if |t-u| ≤ 2 then
    if Middle t u then 41 / 2
    else if C.CheapEdge t u then 39 / 2
    else 19
  else 16

theorem edgeBudget_bounds (C : TwoRefContext) (t u : ℝ) :
    16 ≤ C.edgeBudget t u ∧ C.edgeBudget t u ≤ C.trialBudget := by
  have hb := C.budget_ge
  unfold edgeBudget
  split_ifs <;> constructor <;> linarith

theorem edgeBudget_comm (C : TwoRefContext) (t u : ℝ) : C.edgeBudget t u = C.edgeBudget u t := by
  have m : Middle t u ↔ Middle u t := by unfold Middle; tauto
  have c : C.CheapEdge t u ↔ C.CheapEdge u t := by
    unfold CheapEdge; rw [min_comm |t| |u|, max_comm |t| |u|]; tauto
  unfold edgeBudget; rw [abs_sub_comm]; split_ifs <;> first | rfl | tauto

namespace BlockContext

variable {C : TwoRefContext}

def TurnGap (B : C.BlockContext) (t y : ℝ) (P : ℝ := 16) : Prop :=
  InStrip y ∧ ∀ j ≤ B.blockRows.length,
    Qval-P < |B.trackPath t j - B.runBlockBackward y j|

end BlockContext
end C95.TwoRefContext
