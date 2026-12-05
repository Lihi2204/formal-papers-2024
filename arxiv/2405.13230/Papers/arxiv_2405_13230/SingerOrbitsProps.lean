module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.SingerDeza
public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.StronglyRegular

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Singer Subgroup $K$-Orbits and $(6, 2, 1, 0; 2)$ $q$-Deza Classification

Formalizes the line-orbit decomposition, $q$-Deza and non-SRG classification, normalizer cycling,
and projective equivalence of Example `\label{ex:singer}` (`lines 492–524`) of
Crnković, De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`main.tex`), under standard Lean axioms. Exact stabilizers and the
$(6t, 2, 1, 0; 2)$ corollary are in `Papers.arxiv_2405_13230.SingerOrbits`.

## Main declarations

- `Papers.arxiv_2405_13230.singerEll1`, `singerEll2`, `singerEll3`: line representatives.
- `Papers.arxiv_2405_13230.singerDezaGraph1`, `singerDezaGraph2`, `singerDezaGraph3`: the three
  non-strongly-regular $(6, 2, 1, 0; 2)$ $q$-Deza graphs under `singerK`.
- `Papers.arxiv_2405_13230.singerKOrbitPair`, `singerKOrbitRep`, `singerKOrbit`: the $11$
  `singerK`-orbits on lines of $\mathrm{PG}(5, 2)$, partitioning all $651$ lines into one orbit
  of size $21$ and ten of size $63$.
- `Papers.arxiv_2405_13230.existsUnique_singerKOrbit`,
  `Papers.arxiv_2405_13230.pairwise_disjoint_singerKOrbit`,
  `Papers.arxiv_2405_13230.ncard_singerKOrbit_zero`,
  `Papers.arxiv_2405_13230.ncard_singerKOrbit_of_ne_zero`: orbit partition and cardinalities.
- `Papers.arxiv_2405_13230.isQDeza_singerDezaGraph1`, `not_isSRG_singerDezaGraph1`,
  `isQDeza_singerKOrbit_iff`: exact classification of the $11$ orbits.
- `Papers.arxiv_2405_13230.map_singerGL_singerDezaGraph1`, `projEquiv_singerDezaGraph1_2`,
  `projEquiv_singerDezaGraph1_3`: normalizer cycling and projective equivalence.
-/

public section
namespace Papers.arxiv_2405_13230
open PaperLib.SubspaceGraph
open scoped Matrix

section BitKHelpers

private structure BitMat6 where (r0 r1 r2 r3 r4 r5 : Fin 64) deriving DecidableEq
private def BitMat6.toFun (m : BitMat6) : Fin 6 → Fin 64
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3 | 4 => m.r4 | 5 => m.r5
private def bitOneMat : BitMat6 := ⟨1, 2, 4, 8, 16, 32⟩
private lemma xor_lt64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 := by
  simpa using Nat.xor_lt_two_pow (n := 6) ha hb
private lemma ite_lt64 (p : Prop) [Decidable p] (r : Fin 64) : (if p then r.1 else 0) < 64 := by
  split_ifs <;> simp [r.2]
private def BitMat6.vecMul (v : Fin 64) (m : BitMat6) : Fin 64 :=
  ⟨(if v.1 % 2 = 1 then m.r0.1 else 0) ^^^ ((if (v.1 / 2) % 2 = 1 then m.r1.1 else 0) ^^^
    ((if (v.1 / 4) % 2 = 1 then m.r2.1 else 0) ^^^ ((if (v.1 / 8) % 2 = 1 then m.r3.1 else 0) ^^^
    ((if (v.1 / 16) % 2 = 1 then m.r4.1 else 0) ^^^
      (if (v.1 / 32) % 2 = 1 then m.r5.1 else 0))))),
    xor_lt64 (ite_lt64 _ m.r0) (xor_lt64 (ite_lt64 _ m.r1) (xor_lt64 (ite_lt64 _ m.r2)
      (xor_lt64 (ite_lt64 _ m.r3) (xor_lt64 (ite_lt64 _ m.r4) (ite_lt64 _ m.r5)))))⟩
private def BitMat6.mul (a b : BitMat6) : BitMat6 :=
  ⟨BitMat6.vecMul a.r0 b, BitMat6.vecMul a.r1 b, BitMat6.vecMul a.r2 b,
    BitMat6.vecMul a.r3 b, BitMat6.vecMul a.r4 b, BitMat6.vecMul a.r5 b⟩
private lemma BitMat6.vecMul_eq (v : Fin 64) (m : BitMat6) :
    m.vecMul v = bitVec6Mul v m.toFun := Fin.ext (by rw [bitVec6Mul_val]; rfl)
private lemma BitMat6.mul_eq (a b : BitMat6) : (a.mul b).toFun = bitMatMul6 a.toFun b.toFun := by
  ext i; fin_cases i <;> rw [bitMatMul6_apply] <;>
    exact congrArg Fin.val (Fin.ext (by rw [bitVec6Mul_val]; rfl))
private lemma bit_one : matrix6ToBit (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) = bitOneMat.toFun := by
  ext i; fin_cases i <;> decide
private lemma bmFun {a b c d e f : Fin 64} {M : Matrix (Fin 6) (Fin 6) (ZMod 2)}
    (h : matrix6ToBit M = ![a, b, c, d, e, f]) :
    (⟨a, b, c, d, e, f⟩ : BitMat6).toFun = matrix6ToBit M := by
  rw [h]; ext i; fin_cases i <;> rfl
private lemma coe_mul_bit {a b : GL (Fin 6) (ZMod 2)} {A B : BitMat6}
    (ha : matrix6ToBit a.1 = A.toFun) (hb : matrix6ToBit b.1 = B.toFun) :
    matrix6ToBit (a * b).1 = (A.mul B).toFun := by
  rw [Matrix.GeneralLinearGroup.coe_mul, matrix6ToBit_mul, ha, hb, ← BitMat6.mul_eq]
private lemma gl_eq_of_bit {a b : GL (Fin 6) (ZMod 2)} {A B : BitMat6}
    (ha : matrix6ToBit a.1 = A.toFun) (hb : matrix6ToBit b.1 = B.toFun) (hab : A = B) :
    a = b :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ congrFun (congrFun (matrix6ToBit_injective
    (ha.trans ((congrArg BitMat6.toFun hab).trans hb.symm))) i) j

private def singerBitMat : BitMat6 := ⟨2, 4, 8, 16, 32, 27⟩
private def singerS3BitMat : BitMat6 := ⟨8, 16, 32, 27, 54, 55⟩
private def singerPhiBitMat : BitMat6 := ⟨40, 3, 48, 2, 32, 53⟩

private def singerKTable : Array BitMat6 := #[
  ⟨1,2,4,8,16,32⟩,⟨8,16,32,27,54,55⟩,⟨27,54,55,53,49,57⟩,⟨53,49,57,41,9,18⟩,⟨41,9,18,36,19,38⟩,
  ⟨36,19,38,23,46,7⟩,⟨23,46,7,14,28,56⟩,⟨14,28,56,43,13,26⟩,⟨43,13,26,52,51,61⟩,
  ⟨52,51,61,33,25,50⟩,⟨33,25,50,63,37,17⟩,⟨63,37,17,34,31,62⟩,⟨34,31,62,39,21,42⟩,
  ⟨39,21,42,15,30,60⟩,⟨15,30,60,35,29,58⟩,⟨35,29,58,47,5,10⟩,⟨47,5,10,20,40,11⟩,
  ⟨20,40,11,22,44,3⟩,⟨22,44,3,6,12,24⟩,⟨6,12,24,48,59,45⟩,⟨48,59,45,1,2,4⟩,⟨40,3,48,2,32,53⟩,
  ⟨44,24,1,16,55,41⟩,⟨12,45,8,54,57,36⟩,⟨59,4,27,49,18,23⟩,⟨2,32,53,9,38,14⟩,⟨16,55,41,19,7,43⟩,
  ⟨54,57,36,46,56,52⟩,⟨49,18,23,28,26,33⟩,⟨9,38,14,13,61,63⟩,⟨19,7,43,51,50,34⟩,
  ⟨46,56,52,25,17,39⟩,⟨28,26,33,37,62,15⟩,⟨13,61,63,31,42,35⟩,⟨51,50,34,21,60,47⟩,
  ⟨25,17,39,30,58,20⟩,⟨37,62,15,29,10,22⟩,⟨31,42,35,5,11,6⟩,⟨21,60,47,40,3,48⟩,
  ⟨30,58,20,44,24,1⟩,⟨29,10,22,12,45,8⟩,⟨5,11,6,59,4,27⟩,⟨55,43,21,3,53,13⟩,⟨57,52,30,24,41,51⟩,
  ⟨18,33,29,45,36,25⟩,⟨38,63,5,4,23,37⟩,⟨7,34,40,32,14,31⟩,⟨56,39,44,55,43,21⟩,
  ⟨26,15,12,57,52,30⟩,⟨61,35,59,18,33,29⟩,⟨50,47,2,38,63,5⟩,⟨17,20,16,7,34,40⟩,
  ⟨62,22,54,56,39,44⟩,⟨42,6,49,26,15,12⟩,⟨60,48,9,61,35,59⟩,⟨58,1,19,50,47,2⟩,
  ⟨10,8,46,17,20,16⟩,⟨11,27,28,62,22,54⟩,⟨3,53,13,42,6,49⟩,⟨24,41,51,60,48,9⟩,
  ⟨45,36,25,58,1,19⟩,⟨4,23,37,10,8,46⟩,⟨32,14,31,11,27,28⟩]

private def singerKMat (k : Fin 63) : BitMat6 :=
  singerKTable[k.1]'(by have : singerKTable.size = 63 := rfl; omega)
private def kElem (k : Fin 63) : GL (Fin 6) (ZMod 2) :=
  singerPhiGL ^ (k.1 / 21) * (singerGL ^ 3) ^ (k.1 % 21)

private lemma bit_s : matrix6ToBit singerGL.1 = singerBitMat.toFun := by
  rw [coe_singerGL, ← bmFun matrix6ToBit_singerMat]; rfl
private lemma bit_s3 : matrix6ToBit (singerGL ^ 3).1 = singerS3BitMat.toFun := by
  rw [pow_succ, pow_succ, pow_one, coe_mul_bit (coe_mul_bit bit_s bit_s) bit_s]
  exact congrArg BitMat6.toFun (by decide)
private lemma bit_p : matrix6ToBit singerPhiGL.1 = singerPhiBitMat.toFun := by
  rw [coe_singerPhiGL, ← bmFun matrix6ToBit_singerPhiMat]; rfl

private lemma singerKMat_base (b : Fin 3) :
    matrix6ToBit (singerPhiGL ^ b.1).1 = (singerKMat ⟨b.1 * 21, by omega⟩).toFun := by
  fin_cases b
  · rw [pow_zero, Matrix.GeneralLinearGroup.coe_one, bit_one]
    exact congrArg BitMat6.toFun (by decide : bitOneMat = singerKMat ⟨0 * 21, by decide⟩)
  · rw [pow_one, bit_p]
    exact congrArg BitMat6.toFun (by decide : singerPhiBitMat = singerKMat ⟨1 * 21, by decide⟩)
  · rw [pow_succ, pow_one, coe_mul_bit bit_p bit_p]
    exact congrArg BitMat6.toFun (by decide)

private lemma singerKMat_step (b : Fin 3) (a : Fin 20) :
    (singerKMat ⟨b.1 * 21 + a.1, by omega⟩).mul singerS3BitMat =
      singerKMat ⟨b.1 * 21 + a.1 + 1, by omega⟩ := by revert b a; decide

private lemma matrix6ToBit_kElem (k : Fin 63) :
    matrix6ToBit (kElem k).1 = (singerKMat k).toFun := by
  have hba : ∀ (b : Fin 3) (a : ℕ) (_ : a < 21),
      matrix6ToBit (singerPhiGL ^ b.1 * (singerGL ^ 3) ^ a).1 =
        (singerKMat ⟨b.1 * 21 + a, by omega⟩).toFun := by
    intro b a; induction a with
    | zero => intro _; simpa using singerKMat_base b
    | succ a ih =>
      intro ha
      rw [pow_succ, ← mul_assoc, coe_mul_bit (ih (by omega)) bit_s3,
        singerKMat_step b ⟨a, by omega⟩]
      rfl
  have h := hba ⟨k.1 / 21, by omega⟩ (k.1 % 21) (Nat.mod_lt _ (by decide))
  have hk : (⟨(k.1 / 21) * 21 + k.1 % 21, by omega⟩ : Fin 63) = k :=
    Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
  rwa [hk] at h

private lemma mem_singerK_iff_kElem {g : GL (Fin 6) (ZMod 2)} :
    g ∈ singerK ↔ ∃ k : Fin 63, g = kElem k := by
  rw [mem_singerK_iff]; constructor
  · rintro ⟨b, a, rfl⟩; refine ⟨⟨b.1 * 21 + a.1, by omega⟩, ?_⟩
    simp only [kElem, show (b.1 * 21 + a.1) / 21 = b.1 by omega,
      show (b.1 * 21 + a.1) % 21 = a.1 by omega]
  · rintro ⟨k, rfl⟩; exact ⟨⟨k.1 / 21, by omega⟩, ⟨k.1 % 21, Nat.mod_lt _ (by decide)⟩, rfl⟩

private lemma vec6Equiv_rowEquiv_kElem (k : Fin 63) (v : Fin 6 → ZMod 2) :
    vec6Equiv (rowEquiv (kElem k) v) = (singerKMat k).vecMul (vec6Equiv v) := by
  rw [rowEquiv_apply, vec6Equiv_vecMul, matrix6ToBit_kElem, BitMat6.vecMul_eq]

private lemma vec6Equiv_rowEquiv_eq {g : GL (Fin 6) (ZMod 2)} {m : BitMat6}
    (hm : matrix6ToBit g.1 = m.toFun) (v : Fin 6 → ZMod 2) :
    vec6Equiv (rowEquiv g v) = m.vecMul (vec6Equiv v) := by
  rw [rowEquiv_apply, vec6Equiv_vecMul, hm, BitMat6.vecMul_eq]

private lemma vec6Equiv_symm_ne_zero {a : Fin 64} (ha : a ≠ 0) : vec6Equiv.symm a ≠ 0 :=
  fun h ↦ ha (by simpa [vec6Equiv_zero] using congrArg vec6Equiv h)

private lemma bitAdd6_comm (a b : Fin 64) : bitAdd6 a b = bitAdd6 b a :=
  Fin.ext (Nat.xor_comm a.1 b.1)
private lemma bitAdd6_assoc (a b c : Fin 64) :
    bitAdd6 (bitAdd6 a b) c = bitAdd6 a (bitAdd6 b c) :=
  Fin.ext (Nat.xor_assoc a.1 b.1 c.1)
private lemma bitAdd6_self (a : Fin 64) : bitAdd6 a a = 0 :=
  Fin.ext (Nat.xor_self a.1)
private lemma bitAdd6_zero (a : Fin 64) : bitAdd6 a 0 = a :=
  Fin.ext (Nat.xor_zero a.1)
private lemma bitAdd6_cancel_left (a b : Fin 64) : bitAdd6 a (bitAdd6 a b) = b := by
  rw [← bitAdd6_assoc, bitAdd6_self, bitAdd6_comm, bitAdd6_zero]
private lemma bitAdd6_ne_props {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    bitAdd6 a b ≠ 0 ∧ bitAdd6 a b ≠ a ∧ bitAdd6 a b ≠ b := by
  refine ⟨fun h ↦ hab (by
    have h' := congrArg (bitAdd6 a) h
    rw [bitAdd6_cancel_left, bitAdd6_zero] at h'; exact h'.symm), fun h ↦ hb ?_, fun h ↦ ha ?_⟩
  · have h' := congrArg (bitAdd6 a) h; rwa [bitAdd6_cancel_left, bitAdd6_self] at h'
  · have h' := congrArg (bitAdd6 b) (bitAdd6_comm a b ▸ h)
    rwa [bitAdd6_cancel_left, bitAdd6_self] at h'

private def sort3Min2 (a b c : Fin 64) : Fin 64 × Fin 64 :=
  if a ≤ b then
    if b ≤ c then (a, b) else if a ≤ c then (a, c) else (c, a)
  else
    if a ≤ c then (b, a) else if b ≤ c then (b, c) else (c, b)

private def canonPair (a b : Fin 64) : Fin 64 × Fin 64 := sort3Min2 a b (bitAdd6 a b)

private lemma sort3Min2_comm12 {a b c : Fin 64} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sort3Min2 a b c = sort3Min2 b a c := by
  unfold sort3Min2; split_ifs <;> simp_all [Prod.ext_iff] <;> omega

private lemma sort3Min2_comm23 {a b c : Fin 64} (_ : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sort3Min2 a b c = sort3Min2 a c b := by
  unfold sort3Min2; split_ifs <;> simp_all [Prod.ext_iff] <;> omega

private lemma canonPair_parts {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    let p := canonPair a b
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
      (p.1 = a ∨ p.1 = b ∨ p.1 = bitAdd6 a b) ∧ (p.2 = a ∨ p.2 = b ∨ p.2 = bitAdd6 a b) := by
  obtain ⟨hc0, hca, hcb⟩ := bitAdd6_ne_props ha hb hab
  unfold canonPair sort3Min2
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all <;> omega

private lemma canonPair_comm {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    canonPair b a = canonPair a b := by
  obtain ⟨_, hca, hcb⟩ := bitAdd6_ne_props ha hb hab
  simp only [canonPair, bitAdd6_comm b a]
  exact sort3Min2_comm12 hab.symm hcb.symm hca.symm

private lemma canonPair_add_right {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    canonPair a (bitAdd6 a b) = canonPair a b := by
  obtain ⟨_, hca, hcb⟩ := bitAdd6_ne_props ha hb hab
  simp only [canonPair, bitAdd6_cancel_left]
  exact (sort3Min2_comm23 hab hca.symm hcb.symm).symm

private lemma canonPair_add_left {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    canonPair (bitAdd6 a b) b = canonPair a b := by
  obtain ⟨hc0, _, hcb⟩ := bitAdd6_ne_props ha hb hab
  rw [← canonPair_comm ha hb hab, ← canonPair_add_right hb ha hab.symm, bitAdd6_comm a b]
  exact canonPair_comm hb (bitAdd6_comm a b ▸ hc0) (bitAdd6_comm a b ▸ hcb.symm)

private lemma canonPair_eq_of_mem {a b a' b' : Fin 64}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (_ : a' ≠ 0) (_ : b' ≠ 0) (hab' : a' ≠ b')
    (ha_mem : a' = a ∨ a' = b ∨ a' = bitAdd6 a b)
    (hb_mem : b' = a ∨ b' = b ∨ b' = bitAdd6 a b) :
    canonPair a' b' = canonPair a b := by
  obtain ⟨hc0, hca, hcb⟩ := bitAdd6_ne_props ha hb hab
  rcases ha_mem with ha1 | ha1 | ha1 <;> rcases hb_mem with hb1 | hb1 | hb1 <;> rw [ha1, hb1]
  · exact absurd (ha1.trans hb1.symm) hab'
  · exact canonPair_add_right ha hb hab
  · exact canonPair_comm ha hb hab
  · exact absurd (ha1.trans hb1.symm) hab'
  · rw [bitAdd6_comm a b, canonPair_add_right hb ha hab.symm, canonPair_comm ha hb hab]
  · rw [canonPair_comm ha hc0 hca.symm, canonPair_add_right ha hb hab]
  · exact canonPair_add_left ha hb hab
  · exact absurd (ha1.trans hb1.symm) hab'

private lemma span_pair_eq_iff_canonPair {u v u' v' : Fin 6 → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hu' : u' ≠ 0) (hv' : v' ≠ 0) (huv' : u' ≠ v') :
    Submodule.span (ZMod 2) {u, v} = Submodule.span (ZMod 2) {u', v'} ↔
      canonPair (vec6Equiv u) (vec6Equiv v) = canonPair (vec6Equiv u') (vec6Equiv v') := by
  have ha : vec6Equiv u ≠ 0 := fun h ↦ hu ((vec6Equiv_eq_zero_iff u).mp h)
  have hb : vec6Equiv v ≠ 0 := fun h ↦ hv ((vec6Equiv_eq_zero_iff v).mp h)
  have hab : vec6Equiv u ≠ vec6Equiv v := fun h ↦ huv (vec6Equiv.injective h)
  have ha' : vec6Equiv u' ≠ 0 := fun h ↦ hu' ((vec6Equiv_eq_zero_iff u').mp h)
  have hb' : vec6Equiv v' ≠ 0 := fun h ↦ hv' ((vec6Equiv_eq_zero_iff v').mp h)
  have hab' : vec6Equiv u' ≠ vec6Equiv v' := fun h ↦ huv' (vec6Equiv.injective h)
  constructor
  · intro heq
    have hm (w : Fin 6 → ZMod 2) (hw0 : w ≠ 0) (hw : w ∈ Submodule.span (ZMod 2) {u', v'}) :
        vec6Equiv w = vec6Equiv u ∨ vec6Equiv w = vec6Equiv v ∨
          vec6Equiv w = bitAdd6 (vec6Equiv u) (vec6Equiv v) := by
      rw [← heq, mem_span_pair_zmod_two] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd rfl hw0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (vec6Equiv_add u v))
    exact (canonPair_eq_of_mem ha hb hab ha' hb' hab'
      (hm u' hu' (Submodule.subset_span (by simp)))
      (hm v' hv' (Submodule.subset_span (by simp)))).symm
  · intro hcanon
    obtain ⟨hx0, hy0, hxy, hxa, hya⟩ := canonPair_parts ha hb hab
    obtain ⟨_, _, _, hxa', hya'⟩ := canonPair_parts ha' hb' hab'
    let p := canonPair (vec6Equiv u) (vec6Equiv v)
    let x := vec6Equiv.symm p.1
    let y := vec6Equiv.symm p.2
    have hx_ne : x ≠ 0 := vec6Equiv_symm_ne_zero hx0
    have hy_ne : y ≠ 0 := vec6Equiv_symm_ne_zero hy0
    have hxy_ne : x ≠ y := fun h ↦ hxy (by simpa [x, y] using congrArg vec6Equiv h)
    have hmem {a₁ b₁ : Fin 6 → ZMod 2} {z : Fin 64}
        (hz : z = vec6Equiv a₁ ∨ z = vec6Equiv b₁ ∨ z = bitAdd6 (vec6Equiv a₁) (vec6Equiv b₁)) :
        vec6Equiv.symm z ∈ Submodule.span (ZMod 2) {a₁, b₁} := by
      rw [mem_span_pair_zmod_two]
      rcases hz with h | h | h
      · exact Or.inr (Or.inl (vec6Equiv.injective (by simpa using h)))
      · exact Or.inr (Or.inr (Or.inl (vec6Equiv.injective (by simpa using h))))
      · exact Or.inr (Or.inr (Or.inr (vec6Equiv.injective (by
          simpa [vec6Equiv_add] using h))))
    have hx_sub : x ∈ Submodule.span (ZMod 2) {u, v} := hmem hxa
    have hy_sub : y ∈ Submodule.span (ZMod 2) {u, v} := hmem hya
    have hx_sub' : x ∈ Submodule.span (ZMod 2) {u', v'} := by
      dsimp [x, p]; rw [hcanon]; exact hmem hxa'
    have hy_sub' : y ∈ Submodule.span (ZMod 2) {u', v'} := by
      dsimp [y, p]; rw [hcanon]; exact hmem hya'
    have hdim_xy : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {x, y}) = 2 := by
      rw [← span_pair_eq_sup_zmod_two hx_ne hy_ne]
      exact finrank_sup_vertex fun h ↦ hxy_ne ((lineVertex_eq_iff_zmod_two hx_ne hy_ne).mp h)
    have hdim_uv : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {u, v}) = 2 := by
      rw [← span_pair_eq_sup_zmod_two hu hv]
      exact finrank_sup_vertex fun h ↦ huv ((lineVertex_eq_iff_zmod_two hu hv).mp h)
    have hdim_uv' : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {u', v'}) = 2 := by
      rw [← span_pair_eq_sup_zmod_two hu' hv']
      exact finrank_sup_vertex fun h ↦ huv' ((lineVertex_eq_iff_zmod_two hu' hv').mp h)
    have h1 := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.pair_subset hx_sub hy_sub)) (hdim_xy.trans hdim_uv.symm)
    have h2 := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.pair_subset hx_sub' hy_sub')) (hdim_xy.trans hdim_uv'.symm)
    exact h1.symm.trans h2

private def kToOneTable : Array (Fin 63) := #[
  0, 0, 55, 34, 22, 51, 2, 40, 20, 54, 21, 38, 45, 53, 14, 7, 60, 41, 27, 59, 4, 57, 3, 15, 30,
  42, 32, 19, 48, 46, 62, 52, 39, 11, 9, 6, 16, 47, 23, 8, 56, 17, 33, 13, 61, 26, 43, 5, 1, 49,
  24, 58, 12, 18, 44, 35, 36, 31, 25, 50, 29, 28, 37, 10]
private def kToOne (u : Fin 64) : Fin 63 :=
  kToOneTable[u.1]'(by have : kToOneTable.size = 64 := rfl; omega)
private def orbOfOneTable : Array (Fin 11) := #[
  0, 0, 6, 6, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 0, 0, 1, 1, 7, 7, 4, 4, 8, 8, 7, 7, 2, 2, 2, 2, 9, 9,
  9, 9, 8, 8, 10, 10, 5, 5, 4, 4, 5, 5, 1, 1, 10, 10, 3, 3, 6, 6, 8, 8, 7, 7, 10, 10, 6, 6, 3, 3,
  9, 9]
private def orbOfOne (y : Fin 64) : Fin 11 :=
  orbOfOneTable[y.1]'(by have : orbOfOneTable.size = 64 := rfl; omega)
private def witOfOneTable : Array (Fin 63) := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 51, 0, 0, 38, 38, 0, 0, 59, 59, 2, 2, 40,
  40, 0, 0, 62, 62, 15, 15, 0, 0, 45, 45, 21, 21, 53, 53, 22, 22, 16, 16, 20, 20, 34, 34, 3, 3,
  27, 27, 47, 47, 55, 55, 54, 54, 52, 52]
private def witOfOne (y : Fin 64) : Fin 63 :=
  witOfOneTable[y.1]'(by have : witOfOneTable.size = 64 := rfl; omega)

private def orbPair (i : Fin 11) : Fin 64 × Fin 64 :=
  ![(1, 14), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12),
    (1, 2), (1, 18), (1, 22), (1, 30), (1, 36)] i

private lemma kToOne_vecMul : ∀ u : Fin 64, u ≠ 0 →
    (singerKMat (kToOne u)).vecMul u = 1 := by decide
private lemma witOfOne_canon : ∀ y : Fin 64, 2 ≤ y.1 →
    canonPair ((singerKMat (witOfOne y)).vecMul (orbPair (orbOfOne y)).1)
      ((singerKMat (witOfOne y)).vecMul (orbPair (orbOfOne y)).2) = canonPair 1 y := by decide
private lemma orbOfOne_add_one (y : Fin 64) (hy : 2 ≤ y.1) :
    orbOfOne (bitAdd6 1 y) = orbOfOne y := by revert y; decide
private lemma orbOfOne_of_one_mem : ∀ (i : Fin 11) (m : Fin 63),
    let u := (singerKMat m).vecMul (orbPair i).1
    let v := (singerKMat m).vecMul (orbPair i).2
    let c := bitAdd6 u v
    (u = 1 → 2 ≤ v.1 ∧ orbOfOne v = i) ∧
    (v = 1 → 2 ≤ u.1 ∧ orbOfOne u = i) ∧
    (c = 1 → 2 ≤ u.1 ∧ orbOfOne u = i) := by decide
private lemma singerKMat_vecMul_ne {k : Fin 63} {x y : Fin 64} (hx : x ≠ 0) (hxy : x ≠ y) :
    (singerKMat k).vecMul x ≠ 0 ∧ (singerKMat k).vecMul x ≠ (singerKMat k).vecMul y := by
  have h1 : ∀ z : Fin 64,
      (singerKMat k).vecMul z = vec6Equiv (rowEquiv (kElem k) (vec6Equiv.symm z)) :=
    fun z ↦ by rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply]
  rw [h1 x, h1 y]
  refine ⟨fun h0 ↦ hx ?_, fun heq ↦ hxy ?_⟩
  · have h0' : rowEquiv (kElem k) (vec6Equiv.symm x) = 0 :=
      vec6Equiv.injective (h0.trans vec6Equiv_zero.symm)
    have hx0 : vec6Equiv.symm x = 0 := (rowEquiv (kElem k)).injective (h0'.trans (map_zero _).symm)
    simpa [vec6Equiv_zero] using congrArg vec6Equiv hx0
  · exact vec6Equiv.symm.injective ((rowEquiv (kElem k)).injective (vec6Equiv.injective heq))

end BitKHelpers

section LineRepsAndOrbits

/-- First $(6, 2, 1, 0; 2)$ $q$-Deza line representative
$\ell_1 = \langle e_0, e_1 + e_2 \rangle$. -/
def singerEll1 : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]}
theorem singerEll1_def : singerEll1 =
    Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]} := by
  unfold singerEll1; rfl
@[simp, grind =] theorem mem_singerEll1_iff (v : Fin 6 → ZMod 2) :
    v ∈ singerEll1 ↔ v = 0 ∨ v = ![1, 0, 0, 0, 0, 0] ∨ v = ![0, 1, 1, 0, 0, 0] ∨
      v = ![1, 1, 1, 0, 0, 0] := by
  rw [singerEll1_def, mem_span_pair_zmod_two]
  have h : (![(1 : ZMod 2), 0, 0, 0, 0, 0] + ![0, 1, 1, 0, 0, 0] : Fin 6 → ZMod 2) =
      ![1, 1, 1, 0, 0, 0] := by decide
  rw [h]

/-- Second $(6, 2, 1, 0; 2)$ $q$-Deza line representative
$\ell_2 = \langle e_0, e_2 + e_3 \rangle$. -/
def singerEll2 : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]}
theorem singerEll2_def : singerEll2 =
    Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]} := by
  unfold singerEll2; rfl
@[simp, grind =] theorem mem_singerEll2_iff (v : Fin 6 → ZMod 2) :
    v ∈ singerEll2 ↔ v = 0 ∨ v = ![1, 0, 0, 0, 0, 0] ∨ v = ![0, 0, 1, 1, 0, 0] ∨
      v = ![1, 0, 1, 1, 0, 0] := by
  rw [singerEll2_def, mem_span_pair_zmod_two]
  have h : (![(1 : ZMod 2), 0, 0, 0, 0, 0] + ![0, 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) =
      ![1, 0, 1, 1, 0, 0] := by decide
  rw [h]

/-- Third $(6, 2, 1, 0; 2)$ $q$-Deza line representative
$\ell_3 = \langle e_1, e_2 + e_3 \rangle$. -/
def singerEll3 : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {![0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]}
theorem singerEll3_def : singerEll3 =
    Submodule.span (ZMod 2) {![0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]} := by
  unfold singerEll3; rfl
@[simp, grind =] theorem mem_singerEll3_iff (v : Fin 6 → ZMod 2) :
    v ∈ singerEll3 ↔ v = 0 ∨ v = ![0, 1, 0, 0, 0, 0] ∨ v = ![0, 0, 1, 1, 0, 0] ∨
      v = ![0, 1, 1, 1, 0, 0] := by
  rw [singerEll3_def, mem_span_pair_zmod_two]
  have h : (![(0 : ZMod 2), 1, 0, 0, 0, 0] + ![0, 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) =
      ![0, 1, 1, 1, 0, 0] := by decide
  rw [h]

/-- First `singerK`-orbit $q$-Deza graph $K \cdot \ell_1$. -/
def singerDezaGraph1 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll1 = e}
theorem singerDezaGraph1_def : singerDezaGraph1 =
    {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll1 = e} := by
  unfold singerDezaGraph1; rfl
@[simp, grind =] theorem mem_singerDezaGraph1_iff {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    e ∈ singerDezaGraph1 ↔
      ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll1 = e := by
  unfold singerDezaGraph1; rfl

/-- Second `singerK`-orbit $q$-Deza graph $K \cdot \ell_2$. -/
def singerDezaGraph2 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll2 = e}
theorem singerDezaGraph2_def : singerDezaGraph2 =
    {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll2 = e} := by
  unfold singerDezaGraph2; rfl
@[simp, grind =] theorem mem_singerDezaGraph2_iff {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    e ∈ singerDezaGraph2 ↔
      ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll2 = e := by
  unfold singerDezaGraph2; rfl

/-- Third `singerK`-orbit $q$-Deza graph $K \cdot \ell_3$. -/
def singerDezaGraph3 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll3 = e}
theorem singerDezaGraph3_def : singerDezaGraph3 =
    {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll3 = e} := by
  unfold singerDezaGraph3; rfl
@[simp, grind =] theorem mem_singerDezaGraph3_iff {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    e ∈ singerDezaGraph3 ↔
      ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap singerEll3 = e := by
  unfold singerDezaGraph3; rfl

/-- Bitvector pairs representing the $11$ `singerK`-orbits on lines of $\mathrm{PG}(5, 2)$. -/
def singerKOrbitPair (i : Fin 11) : Fin 64 × Fin 64 := orbPair i
theorem singerKOrbitPair_def (i : Fin 11) : singerKOrbitPair i =
    ![(1, 14), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12),
      (1, 2), (1, 18), (1, 22), (1, 30), (1, 36)] i := by
  unfold singerKOrbitPair orbPair; rfl
@[simp, grind =] theorem singerKOrbitPair_apply (i : Fin 11) : singerKOrbitPair i =
    ![(1, 14), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12),
      (1, 2), (1, 18), (1, 22), (1, 30), (1, 36)] i := by
  unfold singerKOrbitPair orbPair; rfl

/-- Representative $2$-dimensional subspace of the $i$-th `singerK`-orbit. -/
def singerKOrbitRep (i : Fin 11) : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2)
    {vec6Equiv.symm (singerKOrbitPair i).1, vec6Equiv.symm (singerKOrbitPair i).2}
theorem singerKOrbitRep_def (i : Fin 11) : singerKOrbitRep i =
    Submodule.span (ZMod 2)
      {vec6Equiv.symm (singerKOrbitPair i).1, vec6Equiv.symm (singerKOrbitPair i).2} := by
  unfold singerKOrbitRep; rfl
@[simp, grind =] theorem mem_singerKOrbitRep_iff {i : Fin 11} {v : Fin 6 → ZMod 2} :
    v ∈ singerKOrbitRep i ↔ v = 0 ∨ v = vec6Equiv.symm (singerKOrbitPair i).1 ∨
      v = vec6Equiv.symm (singerKOrbitPair i).2 ∨
      v = vec6Equiv.symm (bitAdd6 (singerKOrbitPair i).1 (singerKOrbitPair i).2) := by
  rw [singerKOrbitRep_def, mem_span_pair_zmod_two, ← vec6Equiv.symm_apply_apply
    (vec6Equiv.symm (singerKOrbitPair i).1 + vec6Equiv.symm (singerKOrbitPair i).2),
    vec6Equiv_add, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]

/-- The $i$-th `singerK`-orbit on $2$-dimensional subspaces of $\mathbb{F}_2^6$. -/
def singerKOrbit (i : Fin 11) : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap (singerKOrbitRep i) = e}
theorem singerKOrbit_def (i : Fin 11) : singerKOrbit i =
    {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap (singerKOrbitRep i) = e} := by
  unfold singerKOrbit; rfl
@[simp, grind =] theorem mem_singerKOrbit_iff {i : Fin 11}
    {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)} :
    e ∈ singerKOrbit i ↔
      ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap (singerKOrbitRep i) = e := by
  unfold singerKOrbit; rfl

private lemma singerKOrbitPair_props (i : Fin 11) :
    (singerKOrbitPair i).1 ≠ 0 ∧ (singerKOrbitPair i).2 ≠ 0 ∧
      (singerKOrbitPair i).1 ≠ (singerKOrbitPair i).2 := by
  revert i; decide

/-- Each orbit representative `singerKOrbitRep i` is a $2$-dimensional subspace. -/
theorem finrank_singerKOrbitRep (i : Fin 11) :
    Module.finrank (ZMod 2) (singerKOrbitRep i) = 2 := by
  obtain ⟨h1, h2, h12⟩ := singerKOrbitPair_props i
  have h1' : vec6Equiv.symm (singerKOrbitPair i).1 ≠ 0 := vec6Equiv_symm_ne_zero h1
  have h2' : vec6Equiv.symm (singerKOrbitPair i).2 ≠ 0 := vec6Equiv_symm_ne_zero h2
  have h12' : vec6Equiv.symm (singerKOrbitPair i).1 ≠ vec6Equiv.symm (singerKOrbitPair i).2 :=
    fun h ↦ h12 (vec6Equiv.symm.injective h)
  rw [singerKOrbitRep_def, ← span_pair_eq_sup_zmod_two h1' h2']
  exact finrank_sup_vertex fun h ↦ h12' ((lineVertex_eq_iff_zmod_two h1' h2').mp h)

/-- Every `singerKOrbit i` is a subspace graph. -/
theorem isSubspaceGraph_singerKOrbit (i : Fin 11) : IsSubspaceGraph (singerKOrbit i) := by
  rw [isSubspaceGraph_iff]
  rintro e he; obtain ⟨g, _, rfl⟩ := mem_singerKOrbit_iff.mp he
  rw [(Submodule.equivMapOfInjective (rowEquiv g).toLinearMap
    (rowEquiv g).injective _).symm.finrank_eq]
  exact finrank_singerKOrbitRep i

private lemma map_span_pair (g : GL (Fin 6) (ZMod 2)) (u v : Fin 6 → ZMod 2) :
    Submodule.map (rowEquiv g).toLinearMap (Submodule.span (ZMod 2) {u, v}) =
      Submodule.span (ZMod 2) {rowEquiv g u, rowEquiv g v} := by
  rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton, LinearEquiv.coe_coe]

private lemma map_rowEquiv_mul (g h : GL (Fin 6) (ZMod 2))
    (U : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Submodule.map (rowEquiv (g * h)).toLinearMap U =
      Submodule.map (rowEquiv h).toLinearMap (Submodule.map (rowEquiv g).toLinearMap U) := by
  rw [← Submodule.map_comp]; congr 1; exact LinearMap.ext fun v ↦ rowEquiv_mul g h v

private lemma map_rowEquiv_inv (g : GL (Fin 6) (ZMod 2))
    (U : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Submodule.map (rowEquiv g⁻¹).toLinearMap (Submodule.map (rowEquiv g).toLinearMap U) = U := by
  rw [← map_rowEquiv_mul, mul_inv_cancel, rowEquiv_one]; exact Submodule.map_id U

private lemma orbit_eq_of_rep_mem {E₁ E₂ : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    {ℓ₁ ℓ₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (h1 : E₁ = {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap ℓ₁ = e})
    (h2 : E₂ = {e | ∃ g ∈ singerK, Submodule.map (rowEquiv g).toLinearMap ℓ₂ = e})
    (k : GL (Fin 6) (ZMod 2)) (hk : k ∈ singerK)
    (hmap : Submodule.map (rowEquiv k).toLinearMap ℓ₁ = ℓ₂) : E₁ = E₂ := by
  ext e; rw [h1, h2]; constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨k⁻¹ * g, mul_mem (inv_mem hk) hg, ?_⟩
    rw [← hmap, ← map_rowEquiv_mul, mul_inv_cancel_left]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨k * g, mul_mem hk hg, ?_⟩
    rw [← hmap, ← map_rowEquiv_mul]

/-- `singerDezaGraph1` equals `singerKOrbit 2`. -/
theorem singerDezaGraph1_eq_singerKOrbit : singerDezaGraph1 = singerKOrbit 2 := by
  have hrep : singerEll1 = singerKOrbitRep 2 := by
    rw [singerEll1_def, singerKOrbitRep_def]
    congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, singerKOrbitPair_apply]
    have h1 : (![(1 : ZMod 2), 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 1 := by decide
    have h6 : (![(0 : ZMod 2), 1, 1, 0, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 6 := by decide
    rw [h1, h6]; rfl
  rw [singerDezaGraph1_def, singerKOrbit_def, hrep]

/-- `singerDezaGraph2` equals `singerKOrbit 5`. -/
theorem singerDezaGraph2_eq_singerKOrbit : singerDezaGraph2 = singerKOrbit 5 := by
  have hrep : singerEll2 = singerKOrbitRep 5 := by
    rw [singerEll2_def, singerKOrbitRep_def]
    congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, singerKOrbitPair_apply]
    have h1 : (![(1 : ZMod 2), 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 1 := by decide
    have h12 : (![(0 : ZMod 2), 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 12 := by decide
    rw [h1, h12]; rfl
  rw [singerDezaGraph2_def, singerKOrbit_def, hrep]

/-- `singerDezaGraph3` equals `singerKOrbit 9`. -/
theorem singerDezaGraph3_eq_singerKOrbit : singerDezaGraph3 = singerKOrbit 9 := by
  refine orbit_eq_of_rep_mem singerDezaGraph3_def (singerKOrbit_def 9) (kElem 14)
    (mem_singerK_iff_kElem.mpr ⟨14, rfl⟩) ?_
  rw [singerEll3_def, singerKOrbitRep_def, map_span_pair]
  have hu : (![(0 : ZMod 2), 1, 0, 0, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 2 := by decide
  have hv : (![(0 : ZMod 2), 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) = vec6Equiv.symm 12 := by decide
  have hr1 : rowEquiv (kElem 14) (vec6Equiv.symm 2) = vec6Equiv.symm 30 := vec6Equiv.injective (by
    rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  have hr2 : rowEquiv (kElem 14) (vec6Equiv.symm 12) = vec6Equiv.symm 31 := vec6Equiv.injective (by
    rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]; decide)
  rw [hu, hv, hr1, hr2]
  rw [span_pair_eq_iff_canonPair (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  simp only [vec6Equiv.apply_symm_apply, singerKOrbitPair_apply]; decide

private lemma span_vec6_symm_mem_iff {i : Fin 11} {a b : Fin 64}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b} ∈ singerKOrbit i ↔
      orbOfOne ((singerKMat (kToOne a)).vecMul b) = i := by
  have ha' : vec6Equiv.symm a ≠ 0 := vec6Equiv_symm_ne_zero ha
  have hb' : vec6Equiv.symm b ≠ 0 := vec6Equiv_symm_ne_zero hb
  have hab' : vec6Equiv.symm a ≠ vec6Equiv.symm b := fun h ↦ hab (vec6Equiv.symm.injective h)
  let b' := (singerKMat (kToOne a)).vecMul b
  have hb'_ne : b' ≠ 0 ∧ b' ≠ 1 :=
    ⟨(singerKMat_vecMul_ne (k := kToOne a) hb hab.symm).1, fun h1' ↦
      (singerKMat_vecMul_ne (k := kToOne a) ha hab).2 ((kToOne_vecMul a ha).trans h1'.symm)⟩
  have h2b' : 2 ≤ b'.1 := by
    have h0 : b'.1 ≠ 0 := fun h ↦ hb'_ne.1 (Fin.ext h)
    have h1 : b'.1 ≠ 1 := fun h ↦ hb'_ne.2 (Fin.ext h)
    omega
  have hmap_to_one :
      Submodule.map (rowEquiv (kElem (kToOne a))).toLinearMap
        (Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b}) =
        Submodule.span (ZMod 2) {vec6Equiv.symm 1, vec6Equiv.symm b'} := by
    rw [map_span_pair]
    rw [show rowEquiv (kElem (kToOne a)) (vec6Equiv.symm a) = vec6Equiv.symm 1 from
        vec6Equiv.injective (by
          rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
            kToOne_vecMul a ha]),
      show rowEquiv (kElem (kToOne a)) (vec6Equiv.symm b) = vec6Equiv.symm b' from
        vec6Equiv.injective (by
          rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])]
  constructor
  · intro he
    obtain ⟨g, hg, hge⟩ := mem_singerKOrbit_iff.mp he
    obtain ⟨k, rfl⟩ := mem_singerK_iff_kElem.mp hg
    let k' := kToOne a
    have hk' := mem_singerK_iff_kElem.mpr ⟨k', rfl⟩
    have hfull : Submodule.map (rowEquiv (kElem k * kElem k')).toLinearMap (singerKOrbitRep i) =
        Submodule.span (ZMod 2) {vec6Equiv.symm 1, vec6Equiv.symm b'} := by
      rw [map_rowEquiv_mul, hge, hmap_to_one]
    obtain ⟨m, hm⟩ := mem_singerK_iff_kElem.mp (mul_mem (mem_singerK_iff_kElem.mpr ⟨k, rfl⟩) hk')
    rw [hm, singerKOrbitRep_def, singerKOrbitPair, map_span_pair] at hfull
    let u := (singerKMat m).vecMul (orbPair i).1
    let v := (singerKMat m).vecMul (orbPair i).2
    have hu_eq : rowEquiv (kElem m) (vec6Equiv.symm (orbPair i).1) = vec6Equiv.symm u :=
      vec6Equiv.injective (by
        rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
    have hv_eq : rowEquiv (kElem m) (vec6Equiv.symm (orbPair i).2) = vec6Equiv.symm v :=
      vec6Equiv.injective (by
        rw [vec6Equiv_rowEquiv_kElem, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
    rw [hu_eq, hv_eq] at hfull
    have h1in : vec6Equiv.symm (1 : Fin 64) ∈ Submodule.span (ZMod 2)
        {vec6Equiv.symm u, vec6Equiv.symm v} :=
      hfull ▸ Submodule.subset_span (by simp)
    have hbin : vec6Equiv.symm b' ∈ Submodule.span (ZMod 2)
        {vec6Equiv.symm u, vec6Equiv.symm v} :=
      hfull ▸ Submodule.subset_span (by simp)
    have hmem_uv {z : Fin 64} (hz0 : z ≠ 0)
        (hz : vec6Equiv.symm z ∈ Submodule.span (ZMod 2) {vec6Equiv.symm u, vec6Equiv.symm v}) :
        z = u ∨ z = v ∨ z = bitAdd6 u v := by
      rw [mem_span_pair_zmod_two] at hz
      rcases hz with h | h | h | h
      · have hz' := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv_zero] at hz'
        exact absurd hz' hz0
      · have hz' := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at hz'
        exact Or.inl hz'
      · have hz' := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at hz'
        exact Or.inr (Or.inl hz')
      · have hz' := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv_add, vec6Equiv.apply_symm_apply,
          vec6Equiv.apply_symm_apply] at hz'
        exact Or.inr (Or.inr hz')
    have h1_or := hmem_uv (by decide) h1in
    have hb_or := hmem_uv hb'_ne.1 hbin
    have horb := orbOfOne_of_one_mem i m
    change (u = 1 → 2 ≤ v.1 ∧ orbOfOne v = i) ∧ (v = 1 → 2 ≤ u.1 ∧ orbOfOne u = i) ∧
      (bitAdd6 u v = 1 → 2 ≤ u.1 ∧ orbOfOne u = i) at horb
    change orbOfOne b' = i
    rcases h1_or with hu1 | hv1 | hc1
    · obtain ⟨hv2, hvi⟩ := horb.1 hu1.symm
      rcases hb_or with hbu | hbv | hbc
      · exact absurd (hbu.trans hu1.symm) hb'_ne.2
      · rw [hbv]; exact hvi
      · rw [hbc, ← hu1, orbOfOne_add_one v hv2]; exact hvi
    · obtain ⟨hu2, hui⟩ := horb.2.1 hv1.symm
      rcases hb_or with hbu | hbv | hbc
      · rw [hbu]; exact hui
      · exact absurd (hbv.trans hv1.symm) hb'_ne.2
      · rw [hbc, ← hv1, bitAdd6_comm, orbOfOne_add_one u hu2]; exact hui
    · obtain ⟨hu2, hui⟩ := horb.2.2 hc1.symm
      have hv_eq : v = bitAdd6 1 u := by
        have h : bitAdd6 u (bitAdd6 u v) = bitAdd6 u 1 := congrArg (bitAdd6 u) hc1.symm
        rw [bitAdd6_cancel_left, bitAdd6_comm] at h; exact h
      rcases hb_or with hbu | hbv | hbc
      · rw [hbu]; exact hui
      · rw [hbv, hv_eq, orbOfOne_add_one u hu2]; exact hui
      · exact absurd (hbc.trans hc1.symm) hb'_ne.2
  · intro horb
    have hw := witOfOne_canon b' h2b'
    rw [horb] at hw
    let j := witOfOne b'
    have hj_eq : Submodule.map (rowEquiv (kElem j)).toLinearMap (singerKOrbitRep i) =
        Submodule.span (ZMod 2) {vec6Equiv.symm 1, vec6Equiv.symm b'} := by
      have h12 := singerKOrbitPair_props i
      have h1' : vec6Equiv.symm (orbPair i).1 ≠ 0 := vec6Equiv_symm_ne_zero h12.1
      have h2' : vec6Equiv.symm (orbPair i).2 ≠ 0 := vec6Equiv_symm_ne_zero h12.2.1
      have h12' : vec6Equiv.symm (orbPair i).1 ≠ vec6Equiv.symm (orbPair i).2 :=
        fun h ↦ h12.2.2 (vec6Equiv.symm.injective h)
      rw [singerKOrbitRep_def, singerKOrbitPair, map_span_pair, span_pair_eq_iff_canonPair
        (fun h ↦ h1' ((rowEquiv (kElem j)).injective (h.trans (map_zero _).symm)))
        (fun h ↦ h2' ((rowEquiv (kElem j)).injective (h.trans (map_zero _).symm)))
        (fun h ↦ h12' ((rowEquiv (kElem j)).injective h))
        (vec6Equiv_symm_ne_zero (by decide)) (vec6Equiv_symm_ne_zero hb'_ne.1)
        (fun h ↦ hb'_ne.2 (vec6Equiv.symm.injective h).symm)]
      rw [vec6Equiv_rowEquiv_kElem, vec6Equiv_rowEquiv_kElem,
        vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
        vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
      exact hw
    refine mem_singerKOrbit_iff.mpr ⟨kElem j * (kElem (kToOne a))⁻¹,
      mul_mem (mem_singerK_iff_kElem.mpr ⟨j, rfl⟩)
        (inv_mem (mem_singerK_iff_kElem.mpr ⟨kToOne a, rfl⟩)), ?_⟩
    rw [map_rowEquiv_mul, hj_eq, ← hmap_to_one, map_rowEquiv_inv]

end LineRepsAndOrbits

section OrbitPartitionAndCard

private lemma exists_pair_span_eq {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : Module.finrank (ZMod 2) e = 2) :
    ∃ a b : Fin 64, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b} = e := by
  have hne_bot : e ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at he; omega
  obtain ⟨u, hue, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hnot : ¬ e ≤ (ZMod 2) ∙ u := fun hle ↦ by
    have hm := Submodule.finrank_mono hle
    have h1 : Module.finrank (ZMod 2) ((ZMod 2) ∙ u) = 1 := finrank_span_singleton hu0
    rw [he, h1] at hm; omega
  obtain ⟨v, hve, hvu⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hv0 : v ≠ 0 := fun h ↦ hvu (h ▸ Submodule.zero_mem _)
  have huv : u ≠ v := fun h ↦ hvu (h ▸ Submodule.mem_span_singleton_self u)
  refine ⟨vec6Equiv u, vec6Equiv v, fun h ↦ hu0 ((vec6Equiv_eq_zero_iff u).mp h),
    fun h ↦ hv0 ((vec6Equiv_eq_zero_iff v).mp h), fun h ↦ huv (vec6Equiv.injective h), ?_⟩
  rw [vec6Equiv.symm_apply_apply, vec6Equiv.symm_apply_apply]
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u, v}) = 2 := by
    rw [← span_pair_eq_sup_zmod_two hu0 hv0]
    exact finrank_sup_vertex fun h ↦ huv ((lineVertex_eq_iff_zmod_two hu0 hv0).mp h)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset hue hve)) (hdim.trans he.symm)

/-- Every $2$-dimensional subspace of $\mathbb{F}_2^6$ belongs to a unique `singerKOrbit i`. -/
theorem existsUnique_singerKOrbit :
    ∀ e : Submodule (ZMod 2) (Fin 6 → ZMod 2), Module.finrank (ZMod 2) e = 2 →
      ∃! i : Fin 11, e ∈ singerKOrbit i := by
  intro e he
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := exists_pair_span_eq he
  refine ⟨orbOfOne ((singerKMat (kToOne a)).vecMul b),
    (span_vec6_symm_mem_iff ha hb hab).mpr rfl, ?_⟩
  intro j hj
  exact ((span_vec6_symm_mem_iff ha hb hab).mp hj).symm

/-- The $11$ `singerK`-orbits on lines of $\mathrm{PG}(5, 2)$ are pairwise disjoint. -/
theorem pairwise_disjoint_singerKOrbit :
    Pairwise fun i j ↦ Disjoint (singerKOrbit i) (singerKOrbit j) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun e hei hej ↦ hij ?_
  obtain ⟨k, _, huniq⟩ :=
    existsUnique_singerKOrbit e ((isSubspaceGraph_singerKOrbit i).finrank_eq hei)
  exact (huniq i hei).trans (huniq j hej).symm

private lemma canonPair_lt_props {a b : Fin 64} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    0 < (canonPair a b).1.1 ∧ (canonPair a b).1.1 < (canonPair a b).2.1 ∧
      (canonPair a b).2.1 < (bitAdd6 (canonPair a b).1 (canonPair a b).2).1 := by
  obtain ⟨hc0, hca, hcb⟩ := bitAdd6_ne_props ha hb hab
  have hp0 := (canonPair_parts ha hb hab).1
  have hp : (canonPair a b).1.1 ≠ 0 := fun h ↦ hp0 (Fin.ext h)
  refine ⟨Nat.pos_of_ne_zero hp, ?_⟩
  have h1 : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  have h2 : (bitAdd6 a b).1 ≠ a.1 := fun h ↦ hca (Fin.ext h)
  have h3 : (bitAdd6 a b).1 ≠ b.1 := fun h ↦ hcb (Fin.ext h)
  have hbc : bitAdd6 b (bitAdd6 a b) = a := by rw [bitAdd6_comm a b, bitAdd6_cancel_left]
  have hcb_b : bitAdd6 (bitAdd6 a b) b = a := by rw [bitAdd6_assoc, bitAdd6_self, bitAdd6_zero]
  have hca_a : bitAdd6 (bitAdd6 a b) a = b := by rw [bitAdd6_comm _ a, bitAdd6_cancel_left]
  unfold canonPair sort3Min2
  split_ifs <;> simp only [Fin.le_def] at *
  · exact ⟨by omega, by omega⟩
  · rw [bitAdd6_cancel_left]; exact ⟨by omega, by omega⟩
  · rw [hca_a]; exact ⟨by omega, by omega⟩
  · rw [bitAdd6_comm b a]; exact ⟨by omega, by omega⟩
  · rw [hbc]; exact ⟨by omega, by omega⟩
  · rw [hcb_b]; exact ⟨by omega, by omega⟩

private lemma canonPair_eq_self {x y : Fin 64}
    (hxy : x.1 < y.1) (hyc : y.1 < (bitAdd6 x y).1) : canonPair x y = (x, y) := by
  unfold canonPair sort3Min2
  have h1 : x ≤ y := Fin.le_def.mpr hxy.le
  have h2 : y ≤ bitAdd6 x y := Fin.le_def.mpr hyc.le
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]

private def canonLinePairs : List (Fin 64 × Fin 64) :=
  (List.finRange 64).flatMap fun a ↦
    ((List.finRange 64).filter fun b ↦
      decide (0 < a.1 ∧ a.1 < b.1 ∧ b.1 < (bitAdd6 a b).1)).map (a, ·)

private lemma mem_canonLinePairs_iff (p : Fin 64 × Fin 64) :
    p ∈ canonLinePairs ↔ 0 < p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 < (bitAdd6 p.1 p.2).1 := by
  simp only [canonLinePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  refine ⟨?_, fun h ↦ ⟨p.1, p.2, h, Prod.ext rfl rfl⟩⟩
  rintro ⟨a, b, hb, rfl⟩; exact hb

private lemma canonLinePairs_nodup : canonLinePairs.Nodup := by
  rw [canonLinePairs, List.nodup_flatMap]
  refine ⟨fun a _ ↦ ((List.nodup_finRange 64).filter _).map fun _ _ h ↦ (Prod.ext_iff.mp h).2,
    ?_⟩
  refine (List.nodup_finRange 64).imp fun {a₁ a₂} hne p hp₁ hp₂ ↦ ?_
  simp only [List.mem_map, List.mem_filter] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq⟩
  exact hne (congrArg Prod.fst heq).symm

private def orbLinePairs (i : Fin 11) : List (Fin 64 × Fin 64) :=
  canonLinePairs.filter fun p ↦ orbOfOne ((singerKMat (kToOne p.1)).vecMul p.2) == i

private lemma orbLinePairs_nodup (i : Fin 11) : (orbLinePairs i).Nodup :=
  canonLinePairs_nodup.filter _

private lemma mem_orbLinePairs_iff (i : Fin 11) (p : Fin 64 × Fin 64) :
    p ∈ orbLinePairs i ↔
      (0 < p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 < (bitAdd6 p.1 p.2).1) ∧
        orbOfOne ((singerKMat (kToOne p.1)).vecMul p.2) = i := by
  simp only [orbLinePairs, List.mem_filter, mem_canonLinePairs_iff, beq_iff_eq]

private lemma orbLinePairs_length_zero : (orbLinePairs 0).length = 21 := by decide
private lemma orbLinePairs_length_of_ne_zero (i : Fin 11) (hi : i ≠ 0) :
    (orbLinePairs i).length = 63 := by revert i hi; decide

private lemma ncard_singerKOrbit_eq_length (i : Fin 11) :
    (singerKOrbit i).ncard = (orbLinePairs i).length := by
  classical
  have heq : {p : Fin 64 × Fin 64 // p ∈ orbLinePairs i} ≃ ↥(singerKOrbit i) :=
    Equiv.ofBijective (fun p ↦ by
      have hp := (mem_orbLinePairs_iff i p.1).mp p.2
      have ha : p.1.1 ≠ 0 := fun h ↦ by have := hp.1.1; rw [h] at this; omega
      have hb : p.1.2 ≠ 0 := fun h ↦ by have := hp.1; rw [h] at this; omega
      have hab : p.1.1 ≠ p.1.2 := fun h ↦ by have := hp.1.2.1; rw [h] at this; omega
      exact ⟨Submodule.span (ZMod 2) {vec6Equiv.symm p.1.1, vec6Equiv.symm p.1.2},
        (span_vec6_symm_mem_iff ha hb hab).mpr hp.2⟩) ⟨by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
      have hpp := ((mem_orbLinePairs_iff i p).mp hp).1
      have hqq := ((mem_orbLinePairs_iff i q).mp hq).1
      have hp1 : p.1 ≠ 0 := fun h ↦ by have := hpp.1; rw [h] at this; omega
      have hp2 : p.2 ≠ 0 := fun h ↦ by have := hpp.2.1; rw [h] at this; omega
      have hp12 : p.1 ≠ p.2 := fun h ↦ by have := hpp.2.1; rw [h] at this; omega
      have hq1 : q.1 ≠ 0 := fun h ↦ by have := hqq.1; rw [h] at this; omega
      have hq2 : q.2 ≠ 0 := fun h ↦ by have := hqq.2.1; rw [h] at this; omega
      have hq12 : q.1 ≠ q.2 := fun h ↦ by have := hqq.2.1; rw [h] at this; omega
      have hspan := Subtype.ext_iff.mp heq
      dsimp only at hspan
      rw [span_pair_eq_iff_canonPair (vec6Equiv_symm_ne_zero hp1) (vec6Equiv_symm_ne_zero hp2)
        (fun h ↦ hp12 (vec6Equiv.symm.injective h)) (vec6Equiv_symm_ne_zero hq1)
        (vec6Equiv_symm_ne_zero hq2) (fun h ↦ hq12 (vec6Equiv.symm.injective h)),
        vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
        vec6Equiv.apply_symm_apply, canonPair_eq_self hpp.2.1 hpp.2.2,
        canonPair_eq_self hqq.2.1 hqq.2.2] at hspan
      exact Subtype.ext hspan, by
      rintro ⟨e, he⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ :=
        exists_pair_span_eq ((isSubspaceGraph_singerKOrbit i).finrank_eq he)
      let p := canonPair a b
      have hlt := canonPair_lt_props ha hb hab
      have hp_ne := canonPair_parts ha hb hab
      have hspan_eq : Submodule.span (ZMod 2) {vec6Equiv.symm p.1, vec6Equiv.symm p.2} =
          Submodule.span (ZMod 2) {vec6Equiv.symm a, vec6Equiv.symm b} := by
        rw [span_pair_eq_iff_canonPair (vec6Equiv_symm_ne_zero hp_ne.1)
          (vec6Equiv_symm_ne_zero hp_ne.2.1) (fun h ↦ hp_ne.2.2.1 (vec6Equiv.symm.injective h))
          (vec6Equiv_symm_ne_zero ha) (vec6Equiv_symm_ne_zero hb)
          (fun h ↦ hab (vec6Equiv.symm.injective h)),
          vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
          vec6Equiv.apply_symm_apply, canonPair_eq_self hlt.2.1 hlt.2.2]
      have horb : orbOfOne ((singerKMat (kToOne p.1)).vecMul p.2) = i :=
        (span_vec6_symm_mem_iff hp_ne.1 hp_ne.2.1 hp_ne.2.2.1).mp (hspan_eq ▸ he)
      exact ⟨⟨p, (mem_orbLinePairs_iff i p).mpr ⟨hlt, horb⟩⟩, Subtype.ext hspan_eq⟩⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr heq, Nat.card_eq_fintype_card,
    ← List.toFinset_card_of_nodup (orbLinePairs_nodup i), ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The $0$-th `singerK`-orbit has cardinality $21$. -/
theorem ncard_singerKOrbit_zero : (singerKOrbit 0).ncard = 21 :=
  (ncard_singerKOrbit_eq_length 0).trans orbLinePairs_length_zero

/-- Every nonzero `singerK`-orbit (`i ≠ 0`) has cardinality $63$. -/
theorem ncard_singerKOrbit_of_ne_zero {i : Fin 11} (hi : i ≠ 0) :
    (singerKOrbit i).ncard = 63 :=
  (ncard_singerKOrbit_eq_length i).trans (orbLinePairs_length_of_ne_zero i hi)

end OrbitPartitionAndCard

section OrbitDezaAndEquiv

private def adjBit (i : Fin 11) (x y : Fin 64) : Bool :=
  x != 0 && y != 0 && x != y && (orbOfOne ((singerKMat (kToOne x)).vecMul y) == i)

private lemma adjBit_iff {i : Fin 11} {u v : Fin 6 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    adjBit i (vec6Equiv u) (vec6Equiv v) = true ↔
      Adj (singerKOrbit i) (lineVertex (ZMod 2) hu) (lineVertex (ZMod 2) hv) := by
  have hu' : vec6Equiv u ≠ 0 := fun h ↦ hu ((vec6Equiv_eq_zero_iff u).mp h)
  have hv' : vec6Equiv v ≠ 0 := fun h ↦ hv ((vec6Equiv_eq_zero_iff v).mp h)
  rw [adj_iff, ne_eq, lineVertex_eq_iff_zmod_two hu hv, ← ne_eq,
    span_pair_eq_sup_zmod_two hu hv]
  simp only [adjBit, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
  constructor
  · rintro ⟨⟨⟨_, _⟩, huv'⟩, horb⟩
    have huv : u ≠ v := fun h ↦ huv' (congrArg vec6Equiv h)
    refine ⟨huv, ?_⟩
    rw [← vec6Equiv.symm_apply_apply u, ← vec6Equiv.symm_apply_apply v]
    exact (span_vec6_symm_mem_iff hu' hv' huv').mpr horb
  · rintro ⟨huv, hmem⟩
    have huv' : vec6Equiv u ≠ vec6Equiv v := fun h ↦ huv (vec6Equiv.injective h)
    refine ⟨⟨⟨hu', hv'⟩, huv'⟩, (span_vec6_symm_mem_iff hu' hv' huv').mp ?_⟩
    simpa [vec6Equiv.symm_apply_apply] using hmem

/-- Every element of `singerK` stabilizes every `singerKOrbit i`. -/
theorem map_singerK_singerKOrbit (i : Fin 11) {k : GL (Fin 6) (ZMod 2)} (hk : k ∈ singerK) :
    (Submodule.map (rowEquiv k).toLinearMap) '' singerKOrbit i = singerKOrbit i := by
  ext e; simp only [Set.mem_image, mem_singerKOrbit_iff]; constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g * k, mul_mem hg hk, by rw [map_rowEquiv_mul]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g * k⁻¹, mul_mem hg (inv_mem hk), rfl⟩,
      by rw [← map_rowEquiv_mul, inv_mul_cancel_right]⟩

private lemma e0Bit_ne_zero : vec6Equiv.symm (1 : Fin 64) ≠ 0 :=
  vec6Equiv_symm_ne_zero (by decide)

private lemma vertex_eq_lineVertex_nonzeroVec6 (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    X = lineVertex (ZMod 2) (nonzeroVec6EquivVertex.symm X).2 :=
  Subtype.ext ((span_nonzeroVec6EquivVertex_symm X).symm.trans
    (coe_lineVertex (K := ZMod 2) _).symm)

private lemma isRegular_singerKOrbit_two : IsRegular (singerKOrbit 2) 2 := by
  let v0 : Fin 6 → ZMod 2 := vec6Equiv.symm 1
  let v1 : Fin 6 → ZMod 2 := vec6Equiv.symm 6
  let v2 : Fin 6 → ZMod 2 := vec6Equiv.symm 26
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    { toFun := fun c ↦ c 0 • v0 + c 1 • v1 + c 2 • v2
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]; rfl }
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc ↦ by
    have hdec : ∀ c : Fin 3 → ZMod 2,
        c 0 • v0 + c 1 • v1 + c 2 • v2 = 0 → c = 0 := by decide
    exact hdec c hc
  let P1 : Submodule (ZMod 2) (Fin 6 → ZMod 2) := LinearMap.range f
  have hdim1 : Module.finrank (ZMod 2) P1 = 3 := by
    have he := LinearEquiv.ofInjective f (LinearMap.ker_eq_bot.mp hker)
    simpa [P1, Module.finrank_fin_fun] using he.finrank_eq.symm
  have hP1_bit : ∀ x : Fin 64,
      vec6Equiv.symm x ∈ P1 ↔ (x == 0 || x == 1 || adjBit 2 1 x) = true := by
    intro x
    change (∃ c : Fin 3 → ZMod 2, c 0 • v0 + c 1 • v1 + c 2 • v2 = vec6Equiv.symm x) ↔ _
    have hdec : ∀ x : Fin 64,
        (∃ c : Fin 3 → ZMod 2, c 0 • v0 + c 1 • v1 + c 2 • v2 = vec6Equiv.symm x) ↔
          (x == 0 || x == 1 || adjBit 2 1 x) = true := by decide
    exact hdec x
  let X1 : Vertex (ZMod 2) (Fin 6 → ZMod 2) := lineVertex (ZMod 2) e0Bit_ne_zero
  have hcl1 : ∀ Y : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      Y ∈ closedNhd (singerKOrbit 2) X1 ↔ Y.1 ≤ P1 := by
    intro Y
    let y := (nonzeroVec6EquivVertex.symm Y).1
    have hy0 : y ≠ 0 := (nonzeroVec6EquivVertex.symm Y).2
    have hyb : vec6Equiv y ≠ 0 := fun h ↦ hy0 ((vec6Equiv_eq_zero_iff y).mp h)
    have hmemP1 : y ∈ P1 ↔ (vec6Equiv y == 0 || vec6Equiv y == 1 ||
        adjBit 2 1 (vec6Equiv y)) = true := by
      simpa [vec6Equiv.symm_apply_apply] using hP1_bit (vec6Equiv y)
    rw [mem_closedNhd_iff, vertex_le_iff_nonzeroVec6_mem]
    change Y = X1 ∨ Adj (singerKOrbit 2) X1 Y ↔ y ∈ P1
    conv_lhs =>
      rw [vertex_eq_lineVertex_nonzeroVec6 Y, lineVertex_eq_iff_zmod_two,
        ← adjBit_iff e0Bit_ne_zero hy0, vec6Equiv.apply_symm_apply]
    rw [hmemP1]
    simp only [Bool.or_eq_true, beq_iff_eq, hyb, false_or]
    rw [eq_comm (a := y), ← vec6Equiv.injective.eq_iff, vec6Equiv.apply_symm_apply]
    exact ⟨by rintro (h | h); exacts [Or.inl h.symm, Or.inr h],
      by rintro (h | h); exacts [Or.inl h.symm, Or.inr h]⟩
  refine isRegular_iff.mpr ⟨isSubspaceGraph_singerKOrbit 2, fun X ↦ ?_⟩
  obtain ⟨k, hk, hkx⟩ := singerK_point_transitive X1 X
  let e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) := rowEquiv k
  have he : (Submodule.map e.toLinearMap) '' singerKOrbit 2 = singerKOrbit 2 :=
    map_singerK_singerKOrbit 2 hk
  let φ := simpleGraphIsoOfLinearEquiv e he
  refine ⟨P1.map e.toLinearMap, (LinearEquiv.finrank_map_eq e P1).trans hdim1, fun Y ↦ ?_⟩
  let Y1 : Vertex (ZMod 2) (Fin 6 → ZMod 2) := φ.symm Y
  have hY : mapVertex e Y1 = Y :=
    (simpleGraphIsoOfLinearEquiv_apply e he Y1).symm.trans (φ.apply_symm_apply Y)
  have hadj : (simpleGraph (singerKOrbit 2)).Adj X Y ↔
      (simpleGraph (singerKOrbit 2)).Adj X1 Y1 := by
    rw [← hkx, ← hY, ← simpleGraphIsoOfLinearEquiv_apply e he X1,
      ← simpleGraphIsoOfLinearEquiv_apply e he Y1]
    exact φ.map_rel_iff
  rw [mem_closedNhd_iff, ← simpleGraph_adj, hadj, simpleGraph_adj]
  have heq : Y = X ↔ Y1 = X1 := by
    rw [← hY, ← hkx]; exact (mapVertex e).apply_eq_iff_eq
  rw [heq, ← mem_closedNhd_iff, hcl1 Y1]
  constructor
  · intro hle
    rw [← hY, coe_mapVertex]
    exact Submodule.map_mono hle
  · intro hle
    have h1 := Submodule.map_mono (f := e.symm.toLinearMap) hle
    have hl : (Y.1.map e.symm.toLinearMap) = Y1.1 := by
      rw [← hY, coe_mapVertex]; ext z; simp
    have hr : ((P1.map e.toLinearMap).map e.symm.toLinearMap) = P1 := by
      ext z; simp
    rwa [hl, hr] at h1

private def cn2List1 (y : Fin 64) : List (Fin 64) :=
  (List.finRange 64).filter fun z ↦ adjBit 2 1 z && adjBit 2 y z

private lemma cn2List1_nodup (y : Fin 64) : (cn2List1 y).Nodup :=
  (List.nodup_finRange 64).filter _

private lemma cn2List1_len_le (y : Fin 64) (hy : 2 ≤ y.1) :
    (cn2List1 y).length = 0 ∨ (cn2List1 y).length = 1 := by
  revert y hy; decide

private lemma ncard_commonNeighbors_orbit2_one (Y : Vertex (ZMod 2) (Fin 6 → ZMod 2))
    (hne : lineVertex (ZMod 2) e0Bit_ne_zero ≠ Y) :
    ((simpleGraph (singerKOrbit 2)).commonNeighbors
      (lineVertex (ZMod 2) e0Bit_ne_zero) Y).ncard = 0 ∨
    ((simpleGraph (singerKOrbit 2)).commonNeighbors
      (lineVertex (ZMod 2) e0Bit_ne_zero) Y).ncard = 1 := by
  classical
  let y := (nonzeroVec6EquivVertex.symm Y).1
  have hy0 : y ≠ 0 := (nonzeroVec6EquivVertex.symm Y).2
  have hyb0 : vec6Equiv y ≠ 0 := fun h ↦ hy0 ((vec6Equiv_eq_zero_iff y).mp h)
  have hyb1 : vec6Equiv y ≠ 1 := fun h ↦ hne <| by
    rw [vertex_eq_lineVertex_nonzeroVec6 Y, lineVertex_eq_iff_zmod_two]
    exact vec6Equiv.injective ((vec6Equiv.apply_symm_apply 1).trans h.symm)
  have hy2 : 2 ≤ (vec6Equiv y).1 := by
    have h0 : (vec6Equiv y).1 ≠ 0 := fun h ↦ hyb0 (Fin.ext h)
    have h1 : (vec6Equiv y).1 ≠ 1 := fun h ↦ hyb1 (Fin.ext h)
    omega
  let S := (simpleGraph (singerKOrbit 2)).commonNeighbors
    (lineVertex (ZMod 2) e0Bit_ne_zero) Y
  have heq : ↥S ≃ {z : Fin 64 // z ∈ cn2List1 (vec6Equiv y)} :=
    Equiv.ofBijective (fun Z ↦ by
      have hZ := Z.2
      rw [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, simpleGraph_adj] at hZ
      have hZ1 : Adj (singerKOrbit 2) (lineVertex (ZMod 2) e0Bit_ne_zero)
          (lineVertex (ZMod 2) (nonzeroVec6EquivVertex.symm Z.1).2) := by
        rw [← vertex_eq_lineVertex_nonzeroVec6 Z.1]; exact hZ.1
      have hZ2 : Adj (singerKOrbit 2) (lineVertex (ZMod 2) hy0)
          (lineVertex (ZMod 2) (nonzeroVec6EquivVertex.symm Z.1).2) := by
        rw [← vertex_eq_lineVertex_nonzeroVec6 Y, ← vertex_eq_lineVertex_nonzeroVec6 Z.1]
        exact hZ.2
      have h1z := (adjBit_iff e0Bit_ne_zero (nonzeroVec6EquivVertex.symm Z.1).2).mpr hZ1
      have hyz := (adjBit_iff hy0 (nonzeroVec6EquivVertex.symm Z.1).2).mpr hZ2
      rw [vec6Equiv.apply_symm_apply] at h1z
      exact ⟨vec6Equiv (nonzeroVec6EquivVertex.symm Z.1).1,
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp [h1z, hyz]⟩⟩) ⟨by
      rintro ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ heq
      have h1 := congrArg Subtype.val heq
      dsimp only at h1
      exact Subtype.ext
        (nonzeroVec6EquivVertex.symm.injective (Subtype.ext (vec6Equiv.injective h1))),
      by
      rintro ⟨z, hz⟩
      simp only [cn2List1, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true] at hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [adjBit, h] at hz
      let Z : Vertex (ZMod 2) (Fin 6 → ZMod 2) :=
        lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero hz0)
      have hZ1 : Adj (singerKOrbit 2) (lineVertex (ZMod 2) e0Bit_ne_zero) Z := by
        rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero hz0),
          vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
        exact hz.1
      have hZY : Adj (singerKOrbit 2) Y Z := by
        rw [vertex_eq_lineVertex_nonzeroVec6 Y,
          ← adjBit_iff hy0 (vec6Equiv_symm_ne_zero hz0), vec6Equiv.apply_symm_apply]
        exact hz.2
      refine ⟨⟨Z, ⟨simpleGraph_adj.mpr hZ1, simpleGraph_adj.mpr hZY⟩⟩, Subtype.ext ?_⟩
      dsimp only
      rw [nonzeroVec6EquivVertex_symm_lineVertex, vec6Equiv.apply_symm_apply]⟩
  have hnc : S.ncard = (cn2List1 (vec6Equiv y)).length := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
      ← List.toFinset_card_of_nodup (cn2List1_nodup (vec6Equiv y)), ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hnc]; exact cn2List1_len_le (vec6Equiv y) hy2

/-- `singerDezaGraph1` ($K \cdot \ell_1$) is a $(6, 2, 1, 0; 2)$ $q$-Deza graph. -/
theorem isQDeza_singerDezaGraph1 : IsQDeza singerDezaGraph1 2 1 0 := by
  rw [singerDezaGraph1_eq_singerKOrbit, isQDeza_iff]
  refine ⟨isRegular_singerKOrbit_two, by decide, fun X Y hne ↦ ?_⟩
  let X1 := lineVertex (ZMod 2) e0Bit_ne_zero
  obtain ⟨k, hk, hkx⟩ := singerK_point_transitive X X1
  let φ := simpleGraphIsoOfLinearEquiv (rowEquiv k) (map_singerK_singerKOrbit 2 hk)
  have hφX : φ X = X1 := (simpleGraphIsoOfLinearEquiv_apply _ _ _).trans hkx
  have hnc : ((simpleGraph (singerKOrbit 2)).commonNeighbors X Y).ncard =
      ((simpleGraph (singerKOrbit 2)).commonNeighbors X1 (φ Y)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← hφX]
    exact (Nat.card_congr ⟨fun z ↦ ⟨φ z.1, by simpa using φ.map_rel_iff.mpr z.2.1,
      by simpa using φ.map_rel_iff.mpr z.2.2⟩, fun z ↦ ⟨φ.symm z.1,
      by simpa using φ.symm.map_rel_iff.mpr z.2.1,
      by simpa using φ.symm.map_rel_iff.mpr z.2.2⟩,
      fun z ↦ Subtype.ext (φ.symm_apply_apply z.1),
      fun z ↦ Subtype.ext (φ.apply_symm_apply z.1)⟩)
  rw [hnc]
  exact ncard_commonNeighbors_orbit2_one (φ Y) fun h ↦ hne (φ.injective (hφX.trans h))

/-- `singerDezaGraph1` is not strongly regular for any parameters $(2, \ell, \mu)$. -/
theorem not_isSRG_singerDezaGraph1 : ∀ lam mu, ¬ IsSRG singerDezaGraph1 2 lam mu := by
  intro lam mu hsrg
  rw [singerDezaGraph1_eq_singerKOrbit] at hsrg
  let X1 := lineVertex (ZMod 2) e0Bit_ne_zero
  let Y1 := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero (by decide : (2 : Fin 64) ≠ 0))
  let Y2 := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero (by decide : (4 : Fin 64) ≠ 0))
  let Z1 := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero (by decide : (26 : Fin 64) ≠ 0))
  have hnadj1 : ¬ Adj (singerKOrbit 2) X1 Y1 := by
    rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero (by decide)),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    decide
  have hnadj2 : ¬ Adj (singerKOrbit 2) X1 Y2 := by
    rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero (by decide)),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    decide
  have hne1 : X1 ≠ Y1 := fun h ↦ by
    rw [lineVertex_eq_iff_zmod_two] at h
    have := congrArg vec6Equiv h
    rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at this
    exact absurd this (by decide)
  have hne2 : X1 ≠ Y2 := fun h ↦ by
    rw [lineVertex_eq_iff_zmod_two] at h
    have := congrArg vec6Equiv h
    rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at this
    exact absurd this (by decide)
  have hZ1 : Z1 ∈ (simpleGraph (singerKOrbit 2)).commonNeighbors X1 Y1 := by
    rw [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, simpleGraph_adj,
      ← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero (by decide)),
      ← adjBit_iff (vec6Equiv_symm_ne_zero (by decide)) (vec6Equiv_symm_ne_zero (by decide)),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    decide
  have hpos : 0 < ((simpleGraph (singerKOrbit 2)).commonNeighbors X1 Y1).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨Z1, hZ1⟩
  have hzero : (simpleGraph (singerKOrbit 2)).commonNeighbors X1 Y2 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Z hZ
    rw [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, simpleGraph_adj] at hZ
    have h1z : adjBit 2 1 (vec6Equiv (nonzeroVec6EquivVertex.symm Z).1) = true := by
      rw [← vec6Equiv.apply_symm_apply (1 : Fin 64),
        adjBit_iff e0Bit_ne_zero (nonzeroVec6EquivVertex.symm Z).2]
      rw [← vertex_eq_lineVertex_nonzeroVec6 Z]; exact hZ.1
    have hyz : adjBit 2 4 (vec6Equiv (nonzeroVec6EquivVertex.symm Z).1) = true := by
      rw [← vec6Equiv.apply_symm_apply (4 : Fin 64),
        adjBit_iff (vec6Equiv_symm_ne_zero (by decide)) (nonzeroVec6EquivVertex.symm Z).2]
      rw [← vertex_eq_lineVertex_nonzeroVec6 Z]; exact hZ.2
    have hdec : ∀ z : Fin 64, ¬ (adjBit 2 1 z = true ∧ adjBit 2 4 z = true) := by decide
    exact hdec (vec6Equiv (nonzeroVec6EquivVertex.symm Z).1) ⟨h1z, hyz⟩
  have hmu1 := hsrg.ncard_commonNeighbors_of_not_adj hne1 hnadj1
  have hmu2 := hsrg.ncard_commonNeighbors_of_not_adj hne2 hnadj2
  rw [hzero, Set.ncard_empty] at hmu2
  omega

private lemma map_singerGL_singerKOrbit {i j : Fin 11}
    (h : Submodule.map (rowEquiv singerGL).toLinearMap (singerKOrbitRep i) ∈ singerKOrbit j) :
    (Submodule.map (rowEquiv singerGL).toLinearMap) '' singerKOrbit i = singerKOrbit j := by
  ext e; simp only [Set.mem_image, mem_singerKOrbit_iff]; constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [← map_rowEquiv_mul]
    have hconj : singerGL⁻¹ * k * singerGL ∈ singerK := by
      have hc := singerGL_conj_singerK
      have hm : singerGL * (singerGL⁻¹ * k * singerGL) * singerGL⁻¹ ∈
          Subgroup.map (MulAut.conj singerGL).toMonoidHom singerK := by
        rw [hc]; simpa [mul_assoc] using hk
      rw [Subgroup.mem_map] at hm
      obtain ⟨x, hx, hxeq⟩ := hm
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxeq
      have hxk : x = singerGL⁻¹ * k * singerGL := by
        have h1 := congrArg (fun g ↦ singerGL⁻¹ * g * singerGL) hxeq
        simpa [mul_assoc] using h1
      rwa [← hxk]
    obtain ⟨m, hm, hmj⟩ := mem_singerKOrbit_iff.mp h
    refine ⟨m * (singerGL⁻¹ * k * singerGL), mul_mem hm hconj, ?_⟩
    have hmul : k * singerGL = singerGL * (singerGL⁻¹ * k * singerGL) := by group
    rw [map_rowEquiv_mul, hmj, ← map_rowEquiv_mul, ← hmul, map_rowEquiv_mul]
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨m', hm', hm'j⟩ := mem_singerKOrbit_iff.mp h
    have hk_raw : singerGL * (m'⁻¹ * m) * singerGL⁻¹ ∈ singerK := by
      rw [← singerGL_conj_singerK, Subgroup.mem_map]
      exact ⟨m'⁻¹ * m, mul_mem (inv_mem hm') hm, rfl⟩
    refine ⟨_, ⟨singerGL * (m'⁻¹ * m) * singerGL⁻¹, hk_raw, rfl⟩, ?_⟩
    have hmul : (singerGL * (m'⁻¹ * m) * singerGL⁻¹) * singerGL =
        singerGL * (m'⁻¹ * m) := by group
    rw [← map_rowEquiv_mul, hmul, map_rowEquiv_mul, ← hm'j, ← map_rowEquiv_mul,
      mul_inv_cancel_left]

private lemma map_singerGL_rep_mem (i j : Fin 11)
    (h : orbOfOne ((singerKMat (kToOne (singerBitMat.vecMul (orbPair i).1))).vecMul
      (singerBitMat.vecMul (orbPair i).2)) = j) :
    Submodule.map (rowEquiv singerGL).toLinearMap (singerKOrbitRep i) ∈ singerKOrbit j := by
  rw [singerKOrbitRep_def, singerKOrbitPair, map_span_pair]
  have hr1 : rowEquiv singerGL (vec6Equiv.symm (orbPair i).1) =
      vec6Equiv.symm (singerBitMat.vecMul (orbPair i).1) := vec6Equiv.injective (by
    rw [vec6Equiv_rowEquiv_eq bit_s, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
  have hr2 : rowEquiv singerGL (vec6Equiv.symm (orbPair i).2) =
      vec6Equiv.symm (singerBitMat.vecMul (orbPair i).2) := vec6Equiv.injective (by
    rw [vec6Equiv_rowEquiv_eq bit_s, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
  rw [hr1, hr2]
  have h12 := singerKOrbitPair_props i
  have hne : ∀ {x y : Fin 64}, x ≠ 0 → x ≠ y →
      singerBitMat.vecMul x ≠ 0 ∧ singerBitMat.vecMul x ≠ singerBitMat.vecMul y := by
    intro x y hx hxy
    have hinv : ∀ z, singerBitMat.vecMul z = vec6Equiv (rowEquiv singerGL (vec6Equiv.symm z)) :=
      fun z ↦ by rw [vec6Equiv_rowEquiv_eq bit_s, vec6Equiv.apply_symm_apply]
    rw [hinv x, hinv y]
    refine ⟨fun h0 ↦ hx ?_, fun heq ↦ hxy ?_⟩
    · have h0' : rowEquiv singerGL (vec6Equiv.symm x) = 0 :=
        vec6Equiv.injective (h0.trans vec6Equiv_zero.symm)
      simpa [vec6Equiv_zero] using congrArg vec6Equiv
        ((rowEquiv singerGL).injective (h0'.trans (map_zero _).symm))
    · exact vec6Equiv.symm.injective ((rowEquiv singerGL).injective (vec6Equiv.injective heq))
  exact (span_vec6_symm_mem_iff (hne h12.1 h12.2.2).1 (hne h12.2.1 h12.2.2.symm).1
    (hne h12.1 h12.2.2).2).mpr h

/-- The Singer element $\sigma \in N$ maps `singerDezaGraph1` onto `singerDezaGraph3`. -/
theorem map_singerGL_singerDezaGraph1 :
    (Submodule.map (rowEquiv singerGL).toLinearMap) '' singerDezaGraph1 = singerDezaGraph3 := by
  rw [singerDezaGraph1_eq_singerKOrbit, singerDezaGraph3_eq_singerKOrbit]
  exact map_singerGL_singerKOrbit (map_singerGL_rep_mem 2 9 (by decide))

/-- The Singer element $\sigma \in N$ maps `singerDezaGraph3` onto `singerDezaGraph2`. -/
theorem map_singerGL_singerDezaGraph3 :
    (Submodule.map (rowEquiv singerGL).toLinearMap) '' singerDezaGraph3 = singerDezaGraph2 := by
  rw [singerDezaGraph3_eq_singerKOrbit, singerDezaGraph2_eq_singerKOrbit]
  exact map_singerGL_singerKOrbit (map_singerGL_rep_mem 9 5 (by decide))

/-- The Singer element $\sigma \in N$ maps `singerDezaGraph2` onto `singerDezaGraph1`. -/
theorem map_singerGL_singerDezaGraph2 :
    (Submodule.map (rowEquiv singerGL).toLinearMap) '' singerDezaGraph2 = singerDezaGraph1 := by
  rw [singerDezaGraph2_eq_singerKOrbit, singerDezaGraph1_eq_singerKOrbit]
  exact map_singerGL_singerKOrbit (map_singerGL_rep_mem 5 2 (by decide))

/-- The square $\sigma^2 \in N$ maps `singerDezaGraph1` onto `singerDezaGraph2`. -/
theorem map_singerGL_sq_singerDezaGraph1 :
    (Submodule.map (rowEquiv (singerGL ^ 2)).toLinearMap) '' singerDezaGraph1 =
      singerDezaGraph2 := by
  have himg : (Submodule.map (rowEquiv (singerGL * singerGL)).toLinearMap) '' singerDezaGraph1 =
      (Submodule.map (rowEquiv singerGL).toLinearMap) ''
        ((Submodule.map (rowEquiv singerGL).toLinearMap) '' singerDezaGraph1) := by
    ext e; simp only [Set.mem_image]; constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨_, ⟨U, hU, rfl⟩, (map_rowEquiv_mul singerGL singerGL U).symm⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨U, hU, map_rowEquiv_mul singerGL singerGL U⟩
  rw [sq, himg, map_singerGL_singerDezaGraph1, map_singerGL_singerDezaGraph3]

/-- `singerDezaGraph1` and `singerDezaGraph2` are projectively equivalent (via $\sigma^2 \in N$). -/
theorem projEquiv_singerDezaGraph1_2 : ProjEquiv singerDezaGraph1 singerDezaGraph2 :=
  projEquiv_iff.mpr ⟨rowEquiv (singerGL ^ 2), map_singerGL_sq_singerDezaGraph1⟩

/-- `singerDezaGraph1` and `singerDezaGraph3` are projectively equivalent (via $\sigma \in N$). -/
theorem projEquiv_singerDezaGraph1_3 : ProjEquiv singerDezaGraph1 singerDezaGraph3 :=
  projEquiv_iff.mpr ⟨rowEquiv singerGL, map_singerGL_singerDezaGraph1⟩

/-- `singerDezaGraph2` ($K \cdot \ell_2$) is a $(6, 2, 1, 0; 2)$ $q$-Deza graph. -/
theorem isQDeza_singerDezaGraph2 : IsQDeza singerDezaGraph2 2 1 0 :=
  (ProjEquiv.isQDeza_iff projEquiv_singerDezaGraph1_2).mp isQDeza_singerDezaGraph1

/-- `singerDezaGraph3` ($K \cdot \ell_3$) is a $(6, 2, 1, 0; 2)$ $q$-Deza graph. -/
theorem isQDeza_singerDezaGraph3 : IsQDeza singerDezaGraph3 2 1 0 :=
  (ProjEquiv.isQDeza_iff projEquiv_singerDezaGraph1_3).mp isQDeza_singerDezaGraph1

/-- `singerDezaGraph2` is not strongly regular for any parameters $(2, \ell, \mu)$. -/
theorem not_isSRG_singerDezaGraph2 : ∀ lam mu, ¬ IsSRG singerDezaGraph2 2 lam mu :=
  fun lam mu h ↦ not_isSRG_singerDezaGraph1 lam mu (projEquiv_singerDezaGraph1_2.isSRG_iff.mpr h)

/-- `singerDezaGraph3` is not strongly regular for any parameters $(2, \ell, \mu)$. -/
theorem not_isSRG_singerDezaGraph3 : ∀ lam mu, ¬ IsSRG singerDezaGraph3 2 lam mu :=
  fun lam mu h ↦ not_isSRG_singerDezaGraph1 lam mu (projEquiv_singerDezaGraph1_3.isSRG_iff.mpr h)

private lemma not_isQDeza_of_nonclosure {i : Fin 11} (a b : Fin 64)
    (h : a ≠ 0 ∧ b ≠ 0 ∧ bitAdd6 a b ≠ 0 ∧ bitAdd6 a b ≠ 1 ∧
      adjBit i 1 a = true ∧ adjBit i 1 b = true ∧ adjBit i 1 (bitAdd6 a b) = false) :
    ¬ IsQDeza (singerKOrbit i) 2 1 0 := by
  intro hdeza
  obtain ⟨ha, hb, hc0, hc1, hadjA, hadjB, hnadjC⟩ := h
  have hreg := hdeza.isRegular
  let X1 := lineVertex (ZMod 2) e0Bit_ne_zero
  have ha_mem : vec6Equiv.symm a ∈ hreg.nhdSubspace X1 := by
    rw [← lineVertex_le_iff_mem (vec6Equiv_symm_ne_zero ha)]
    refine (hreg.adj_iff_ne_and_le_nhdSubspace.mp ?_).2
    rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero ha),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    exact hadjA
  have hb_mem : vec6Equiv.symm b ∈ hreg.nhdSubspace X1 := by
    rw [← lineVertex_le_iff_mem (vec6Equiv_symm_ne_zero hb)]
    refine (hreg.adj_iff_ne_and_le_nhdSubspace.mp ?_).2
    rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero hb),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    exact hadjB
  have hsum_mem : vec6Equiv.symm (bitAdd6 a b) ∈ hreg.nhdSubspace X1 := by
    have heq : vec6Equiv.symm (bitAdd6 a b) = vec6Equiv.symm a + vec6Equiv.symm b :=
      vec6Equiv.injective (by
        rw [vec6Equiv_add, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
          vec6Equiv.apply_symm_apply])
    rw [heq]; exact (hreg.nhdSubspace X1).add_mem ha_mem hb_mem
  have hneC : X1 ≠ lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero hc0) := fun h ↦ hc1 <| by
    rw [lineVertex_eq_iff_zmod_two] at h
    have := congrArg vec6Equiv h
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, eq_comm] at this
  have hadjC := hreg.adj_iff_ne_and_le_nhdSubspace.mpr
    ⟨hneC, (lineVertex_le_iff_mem (vec6Equiv_symm_ne_zero hc0)).mpr hsum_mem⟩
  rw [← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero hc0),
    vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, hnadjC] at hadjC
  exact Bool.false_ne_true hadjC

private lemma not_isQDeza_of_two_commonNeighbors {i : Fin 11} (y z1 z2 : Fin 64)
    (h : y ≠ 0 ∧ y ≠ 1 ∧ z1 ≠ 0 ∧ z2 ≠ 0 ∧ z1 ≠ z2 ∧
      adjBit i 1 z1 = true ∧ adjBit i y z1 = true ∧
      adjBit i 1 z2 = true ∧ adjBit i y z2 = true) :
    ¬ IsQDeza (singerKOrbit i) 2 1 0 := by
  intro hdeza
  obtain ⟨hy0, hy1, hz1, hz2, hz12, h11, hy1', h12, hy2'⟩ := h
  let X1 := lineVertex (ZMod 2) e0Bit_ne_zero
  let Y := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero hy0)
  let Z1 := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero hz1)
  let Z2 := lineVertex (ZMod 2) (vec6Equiv_symm_ne_zero hz2)
  have hne : X1 ≠ Y := fun h ↦ hy1 <| by
    rw [lineVertex_eq_iff_zmod_two] at h
    have := congrArg vec6Equiv h
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, eq_comm] at this
  have hneZ : Z1 ≠ Z2 := fun h ↦ hz12 <| by
    rw [lineVertex_eq_iff_zmod_two] at h
    have := congrArg vec6Equiv h
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at this
  have hZ1 : Z1 ∈ (simpleGraph (singerKOrbit i)).commonNeighbors X1 Y := by
    rw [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, simpleGraph_adj,
      ← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero hz1),
      ← adjBit_iff (vec6Equiv_symm_ne_zero hy0) (vec6Equiv_symm_ne_zero hz1),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    exact ⟨h11, hy1'⟩
  have hZ2 : Z2 ∈ (simpleGraph (singerKOrbit i)).commonNeighbors X1 Y := by
    rw [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, simpleGraph_adj,
      ← adjBit_iff e0Bit_ne_zero (vec6Equiv_symm_ne_zero hz2),
      ← adjBit_iff (vec6Equiv_symm_ne_zero hy0) (vec6Equiv_symm_ne_zero hz2),
      vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply]
    exact ⟨h12, hy2'⟩
  have hle : 2 ≤ ((simpleGraph (singerKOrbit i)).commonNeighbors X1 Y).ncard := by
    calc 2 = ({Z1, Z2} : Set _).ncard := (Set.ncard_pair hneZ).symm
      _ ≤ ((simpleGraph (singerKOrbit i)).commonNeighbors X1 Y).ncard :=
          Set.ncard_le_ncard (Set.pair_subset hZ1 hZ2) (Set.toFinite _)
  rcases hdeza.commonNeighbors_eq hne with hc | hc <;> omega

/-- Complete classification of the $11$ `singerK`-orbits on lines of $\mathrm{PG}(5, 2)$:
precisely orbits `2`, `5`, and `9` yield $(6, 2, 1, 0; 2)$ $q$-Deza graphs. -/
theorem isQDeza_singerKOrbit_iff (i : Fin 11) :
    IsQDeza (singerKOrbit i) 2 1 0 ↔ i = 2 ∨ i = 5 ∨ i = 9 := by
  constructor
  · intro hdeza
    fin_cases i
    · have h := hdeza.isRegular.ncard_edges_eq_div
      dsimp only at h
      rw [ZMod.card, Module.finrank_fin_fun] at h
      have hq2 : qBinom 2 2 1 = 3 := by decide
      have hq6 : qBinom 2 6 1 = 63 := by decide
      rw [hq2, hq6] at h
      change (singerKOrbit 0).ncard = 63 * 3 / 3 at h
      rw [ncard_singerKOrbit_zero] at h
      omega
    · exact absurd hdeza (not_isQDeza_of_nonclosure 4 16 (by decide))
    · simp
    · exact absurd hdeza (not_isQDeza_of_nonclosure 8 48 (by decide))
    · exact absurd hdeza (not_isQDeza_of_nonclosure 10 20 (by decide))
    · simp
    · exact absurd hdeza (not_isQDeza_of_nonclosure 2 50 (by decide))
    · exact absurd hdeza (not_isQDeza_of_nonclosure 18 24 (by decide))
    · exact absurd hdeza (not_isQDeza_of_two_commonNeighbors 22 23 34 (by decide))
    · simp
    · exact absurd hdeza (not_isQDeza_of_nonclosure 36 46 (by decide))
  · rintro (rfl | rfl | rfl)
    · rw [← singerDezaGraph1_eq_singerKOrbit]; exact isQDeza_singerDezaGraph1
    · rw [← singerDezaGraph2_eq_singerKOrbit]; exact isQDeza_singerDezaGraph2
    · rw [← singerDezaGraph3_eq_singerKOrbit]; exact isQDeza_singerDezaGraph3

/-- Precomputed `Fin 64` adjacency list for `singerDezaGraph1` (`singerKOrbit 2`). -/
@[expose] def singerDeza1Nhd (x : Fin 64) : List (Fin 64) :=
  (#[[], [6,7,26,27,28,29], [13,15,21,23,24,26], [25,26,33,34,56,59],
    [17,21,35,39,50,54], [8,13,49,52,57,60], [1,7,18,19,20,21], [1,6,10,11,12,13],
    [5,13,48,53,56,61], [22,31,33,40,55,62], [7,13,33,38,43,44], [7,12,51,52,56,63],
    [7,11,34,37,41,46], [2,5,7,8,10,15], [16,30,36,42,52,58], [2,13,32,34,45,47],
    [14,30,35,45,51,61], [4,21,32,36,49,53], [6,20,40,46,58,60], [6,21,42,44,57,63],
    [6,18,35,37,49,55], [2,4,6,17,19,23], [9,31,38,47,48,57], [2,21,41,43,60,62],
    [2,26,37,39,61,63], [3,26,44,47,53,54], [1,2,3,24,25,27], [1,26,40,41,50,51],
    [1,29,38,39,58,59], [1,28,42,43,54,55], [14,16,32,46,48,62], [9,22,36,45,50,59],
    [15,17,30,47,49,62], [3,9,10,34,40,43], [3,12,15,33,45,46], [4,16,20,39,51,55],
    [14,17,31,42,53,59], [12,20,24,41,49,61], [10,22,28,44,48,58], [4,24,28,35,59,63],
    [9,18,27,33,51,58], [12,23,27,37,50,62], [14,19,29,36,55,57], [10,23,29,33,54,60],
    [10,19,25,38,53,63], [15,16,31,34,50,61], [12,18,30,34,48,60], [15,22,25,32,54,57],
    [8,22,30,38,46,56], [5,17,20,32,37,52], [4,27,31,41,45,54], [11,16,27,35,40,56],
    [5,11,14,49,58,63], [8,17,25,36,44,61], [4,25,29,43,47,50], [9,20,29,35,42,62],
    [3,8,11,48,51,59], [5,19,22,42,47,60], [14,18,28,38,40,52], [3,28,31,36,39,56],
    [5,18,23,43,46,57], [8,16,24,37,45,53], [9,23,30,32,41,55], [11,19,24,39,44,52]] :
    Array (List (Fin 64))).getD x.1 []

private lemma filter_adjBit2_0 : ∀ x : Fin 16,
    (List.finRange 64).filter (adjBit 2 ⟨x.1, by omega⟩) =
      singerDeza1Nhd ⟨x.1, by omega⟩ := by decide
private lemma filter_adjBit2_1 : ∀ x : Fin 16,
    (List.finRange 64).filter (adjBit 2 ⟨x.1 + 16, by omega⟩) =
      singerDeza1Nhd ⟨x.1 + 16, by omega⟩ := by decide
private lemma filter_adjBit2_2 : ∀ x : Fin 16,
    (List.finRange 64).filter (adjBit 2 ⟨x.1 + 32, by omega⟩) =
      singerDeza1Nhd ⟨x.1 + 32, by omega⟩ := by decide
private lemma filter_adjBit2_3 : ∀ x : Fin 16,
    (List.finRange 64).filter (adjBit 2 ⟨x.1 + 48, by omega⟩) =
      singerDeza1Nhd ⟨x.1 + 48, by omega⟩ := by decide

private lemma filter_adjBit2_eq (x : Fin 64) :
    (List.finRange 64).filter (adjBit 2 x) = singerDeza1Nhd x := by
  rcases Nat.lt_or_ge x.1 16 with h0 | h16
  · exact filter_adjBit2_0 ⟨x.1, h0⟩
  · rcases Nat.lt_or_ge x.1 32 with h1 | h32
    · have := filter_adjBit2_1 ⟨x.1 - 16, by omega⟩
      rwa [show (⟨(⟨x.1 - 16, by omega⟩ : Fin 16).1 + 16, by omega⟩ : Fin 64) = x from
        Fin.ext (by dsimp; omega)] at this
    · rcases Nat.lt_or_ge x.1 48 with h2 | h48
      · have := filter_adjBit2_2 ⟨x.1 - 32, by omega⟩
        rwa [show (⟨(⟨x.1 - 32, by omega⟩ : Fin 16).1 + 32, by omega⟩ : Fin 64) = x from
          Fin.ext (by dsimp; omega)] at this
      · have := filter_adjBit2_3 ⟨x.1 - 48, by omega⟩
        rwa [show (⟨(⟨x.1 - 48, by omega⟩ : Fin 16).1 + 48, by omega⟩ : Fin 64) = x from
          Fin.ext (by dsimp; omega)] at this

/-- Adjacency in `singerDezaGraph1` in terms of `singerDeza1Nhd`. -/
@[simp, grind =]
theorem mem_singerDeza1Nhd_iff {u v : Fin 6 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    vec6Equiv v ∈ singerDeza1Nhd (vec6Equiv u) ↔
      Adj singerDezaGraph1 (lineVertex (ZMod 2) hu) (lineVertex (ZMod 2) hv) := by
  rw [singerDezaGraph1_eq_singerKOrbit, ← adjBit_iff hu hv, ← filter_adjBit2_eq]
  simp

end OrbitDezaAndEquiv

end Papers.arxiv_2405_13230
