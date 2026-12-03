/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UnicodeBasic
public import Batteries.Data.Char.Basic
meta import UnicodeBasic
meta import Batteries.Data.Char.Basic

set_option trustEvalAsAxioms true

public section

namespace Unicode

/-- The general category of a code point is exactly one of the 30 basic categories. -/
theorem lookupGC_mem {c : UInt32} (h : c ≤ Unicode.max) : lookupGC c ∈ [GC.Lu, GC.Ll, GC.Lt,
    GC.Lm, GC.Lo, GC.Mn, GC.Mc, GC.Me, GC.Nd, GC.Nl, GC.No, GC.Pc, GC.Pd, GC.Ps, GC.Pe, GC.Pi,
    GC.Pf, GC.Po, GC.Sm, GC.Sc, GC.Sk, GC.So, GC.Zs, GC.Zl, GC.Zp, GC.Cc, GC.Cf, GC.Cs, GC.Co,
    GC.Cn] := by
  have : ∀ n : Fin 0x110000, lookupGC n.val.toUInt32 ∈ [GC.Lu, GC.Ll, GC.Lt, GC.Lm, GC.Lo,
      GC.Mn, GC.Mc, GC.Me, GC.Nd, GC.Nl, GC.No, GC.Pc, GC.Pd, GC.Ps, GC.Pe, GC.Pi, GC.Pf, GC.Po,
      GC.Sm, GC.Sc, GC.Sk, GC.So, GC.Zs, GC.Zl, GC.Zp, GC.Cc, GC.Cf, GC.Cs, GC.Co, GC.Cn] := by
    native_decide
  have hc : c.toNat < 0x110000 := by
    simp only [Unicode.max, UInt32.le_iff_toNat_le] at h; grind
  simpa using this ⟨c.toNat, hc⟩

/-- The general category of a character is exactly one of the 30 basic categories. -/
theorem getGC_mem (c : Char) : getGC c ∈ [GC.Lu, GC.Ll, GC.Lt, GC.Lm, GC.Lo, GC.Mn, GC.Mc, GC.Me,
    GC.Nd, GC.Nl, GC.No, GC.Pc, GC.Pd, GC.Ps, GC.Pe, GC.Pi, GC.Pf, GC.Po, GC.Sm, GC.Sc, GC.Sk,
    GC.So, GC.Zs, GC.Zl, GC.Zp, GC.Cc, GC.Cf, GC.Cs, GC.Co, GC.Cn] := by
  revert c; native_decide

/-- Abbreviations of the 30 basic categories round trip. -/
theorem GC.ofAbbrev?_toAbbrev! {x : GC} (h : x ∈ [GC.Lu, GC.Ll, GC.Lt, GC.Lm, GC.Lo, GC.Mn, GC.Mc, GC.Me, GC.Nd, GC.Nl, GC.No, GC.Pc,
    GC.Pd, GC.Ps, GC.Pe, GC.Pi, GC.Pf, GC.Po, GC.Sm, GC.Sc, GC.Sk, GC.So, GC.Zs, GC.Zl, GC.Zp, GC.Cc,
    GC.Cf, GC.Cs, GC.Co, GC.Cn]) :
    GC.ofAbbrev? x.toAbbrev!.toSlice = some x := by
  revert x; native_decide

@[simp] theorem GC.ofAbbrev?_toAbbrev!_getGC (c : Char) :
    GC.ofAbbrev? (getGC c).toAbbrev!.toSlice = some (getGC c) :=
  GC.ofAbbrev?_toAbbrev! (getGC_mem c)

namespace GeneralCategory

theorem isCasedLetter_iff {c : Char} :
    isCasedLetter c ↔ isUppercaseLetter c ∨ isLowercaseLetter c ∨ isTitlecaseLetter c := by
  simp only [isCasedLetter, isUppercaseLetter, isLowercaseLetter, isTitlecaseLetter,
    decide_eq_true_eq]
  show getGC c ⊆ GC.LC ↔ getGC c ⊆ GC.Lu ∨ getGC c ⊆ GC.Ll ∨ getGC c ⊆ GC.Lt
  generalize getGC c = g, getGC_mem c = h
  revert g; decide

/-- No character is a surrogate. -/
@[simp] theorem isSurrogate_eq_false (c : Char) : isSurrogate c = false := by
  revert c; native_decide

local macro "gc_subset" : tactic =>
  `(tactic| (simp only [decide_eq_true_eq]; exact GC.mem_of_subset_of_mem (by decide)))

theorem isCasedLetter_of_isUppercaseLetter {c : Char} :
    isUppercaseLetter c → isCasedLetter c := by gc_subset
theorem isCasedLetter_of_isLowercaseLetter {c : Char} :
    isLowercaseLetter c → isCasedLetter c := by gc_subset
theorem isCasedLetter_of_isTitlecaseLetter {c : Char} :
    isTitlecaseLetter c → isCasedLetter c := by gc_subset
theorem isLetter_of_isCasedLetter {c : Char} : isCasedLetter c → isLetter c := by gc_subset
theorem isLetter_of_isModifierLetter {c : Char} : isModifierLetter c → isLetter c := by gc_subset
theorem isLetter_of_isOtherLetter {c : Char} : isOtherLetter c → isLetter c := by gc_subset

theorem isMark_of_isNonspacingMark {c : Char} : isNonspacingMark c → isMark c := by gc_subset
theorem isMark_of_isSpacingMark {c : Char} : isSpacingMark c → isMark c := by gc_subset
theorem isMark_of_isEnclosingMark {c : Char} : isEnclosingMark c → isMark c := by gc_subset

theorem isNumber_of_isDecimalNumber {c : Char} : isDecimalNumber c → isNumber c := by gc_subset
theorem isNumber_of_isLetterNumber {c : Char} : isLetterNumber c → isNumber c := by gc_subset
theorem isNumber_of_isOtherNumber {c : Char} : isOtherNumber c → isNumber c := by gc_subset

theorem isPunctuation_of_isConnectorPunctuation {c : Char} :
    isConnectorPunctuation c → isPunctuation c := by gc_subset
theorem isPunctuation_of_isDashPunctuation {c : Char} :
    isDashPunctuation c → isPunctuation c := by gc_subset
theorem isGroupPunctuation_of_isOpenPunctuation {c : Char} :
    isOpenPunctuation c → isGroupPunctuation c := by gc_subset
theorem isGroupPunctuation_of_isClosePunctuation {c : Char} :
    isClosePunctuation c → isGroupPunctuation c := by gc_subset
theorem isPunctuation_of_isGroupPunctuation {c : Char} :
    isGroupPunctuation c → isPunctuation c := by gc_subset
theorem isQuotePunctuation_of_isInitialPunctuation {c : Char} :
    isInitialPunctuation c → isQuotePunctuation c := by gc_subset
theorem isQuotePunctuation_of_isFinalPunctuation {c : Char} :
    isFinalPunctuation c → isQuotePunctuation c := by gc_subset
theorem isPunctuation_of_isQuotePunctuation {c : Char} :
    isQuotePunctuation c → isPunctuation c := by gc_subset
theorem isPunctuation_of_isOtherPunctuation {c : Char} :
    isOtherPunctuation c → isPunctuation c := by gc_subset

theorem isSymbol_of_isMathSymbol {c : Char} : isMathSymbol c → isSymbol c := by gc_subset
theorem isSymbol_of_isCurrencySymbol {c : Char} : isCurrencySymbol c → isSymbol c := by gc_subset
theorem isSymbol_of_isModifierSymbol {c : Char} : isModifierSymbol c → isSymbol c := by gc_subset
theorem isSymbol_of_isOtherSymbol {c : Char} : isOtherSymbol c → isSymbol c := by gc_subset

theorem isSeparator_of_isSpaceSeparator {c : Char} :
    isSpaceSeparator c → isSeparator c := by gc_subset
theorem isSeparator_of_isLineSeparator {c : Char} :
    isLineSeparator c → isSeparator c := by gc_subset
theorem isSeparator_of_isParagraphSeparator {c : Char} :
    isParagraphSeparator c → isSeparator c := by gc_subset

theorem isOther_of_isControl {c : Char} : isControl c → isOther c := by gc_subset
theorem isOther_of_isFormat {c : Char} : isFormat c → isOther c := by gc_subset
theorem isOther_of_isSurrogate {c : Char} : isSurrogate c → isOther c := by gc_subset
theorem isOther_of_isPrivateUse {c : Char} : isPrivateUse c → isOther c := by gc_subset
theorem isOther_of_isUnassigned {c : Char} : isUnassigned c → isOther c := by gc_subset

/-- Every character is in exactly one of the seven major categories. -/
theorem count_majorCategories (c : Char) : [isLetter c, isMark c, isNumber c, isPunctuation c,
    isSymbol c, isSeparator c, isOther c].count true = 1 := by
  show [decide (getGC c ⊆ GC.L), decide (getGC c ⊆ GC.M), decide (getGC c ⊆ GC.N),
    decide (getGC c ⊆ GC.P), decide (getGC c ⊆ GC.S), decide (getGC c ⊆ GC.Z),
    decide (getGC c ⊆ GC.C)].count true = 1
  generalize getGC c = g, getGC_mem c = h
  revert g; decide

theorem isControl_iff {c : Char} : isControl c ↔ c.val < 0x20 ∨ 0x7F ≤ c.val ∧ c.val ≤ 0x9F := by
  revert c; native_decide

theorem isPrivateUse_iff {c : Char} : isPrivateUse c ↔ 0xE000 ≤ c.val ∧ c.val ≤ 0xF8FF ∨
    0xF0000 ≤ c.val ∧ c.val ≤ 0xFFFFD ∨ 0x100000 ≤ c.val ∧ c.val ≤ 0x10FFFD := by
  revert c; native_decide

end GeneralCategory

end Unicode
