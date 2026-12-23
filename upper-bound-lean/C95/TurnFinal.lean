module

public import C95.TurnRow
public import C95.TurnTerminal

@[expose] public section
noncomputable section

namespace C95

theorem no_two_ref_context (C : TwoRefContext) : False := by
  obtain ⟨B⟩ := C.exists_block
  rcases TwoRefContext.exit_is_final_or_close B with hf | ⟨i, hi, hm, he, hl, hu⟩
  · exact B.exclude_final hf
  · let R : C.RowMark := ⟨i, hi, hm⟩
    apply B.exclude_row (R:=R) he
    change |C.body[i].size - Hval| ≤ 20
    exact abs_le.mpr ⟨by linarith, hu⟩

end C95
