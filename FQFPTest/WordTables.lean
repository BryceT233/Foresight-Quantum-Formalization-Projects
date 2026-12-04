/-
Copyright (c) 2026 Shanghai Fuxi Quantum Technology Co., Ltd.. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FQFP authors
-/
import FQFP.Algebra.Word.Enumeration
import FQFP.Algebra.Word.Compatibility

/-!
# Regression checks for word table enumeration and collection
-/

open FQFP

example : (CoeffWordTable.fixedWords 2 5).length = 32 :=
  CoeffWordTable.length_fixedWords 2 5

example : (CoeffWordTable.fixedWords 3 7).length = 2187 :=
  CoeffWordTable.length_fixedWords 3 7

example : (CoeffWordTable.fixedWords 2 5).Nodup :=
  CoeffWordTable.fixedWords_nodup 2 5

example : (CoeffWordTable.fixedWords 3 7).all (fun w => w.length == 7) = true :=
  List.all_eq_true.mpr fun w hw => beq_iff_eq.mpr
    ((CoeffWordTable.mem_fixedWords_iff_length 3 7 w).mp hw)

example : (CoeffWordTable.fixedWords 3 7).Nodup :=
  CoeffWordTable.fixedWords_nodup 3 7

example : WordTable.collapse ([([true], 1), ([false], 2), ([true], -1)] :
    WordTable.Table Bool) = [([true], 0), ([false], 2)] := by decide
