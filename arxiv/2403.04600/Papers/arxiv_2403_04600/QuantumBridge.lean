module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Defs
public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# $\mathbb{F}_4$ Hermitian Dual-Containing Codes and Binary Quantum Stabilizer Bridges

Formalization of the quantum stabilizer and Hermitian self-dual extension bridges cited and
applied in Section 4 of Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi
(`arXiv:2403.04600v1`):

1. **Symplectic $\mathbb{F}_4 \leftrightarrow \mathbb{F}_2^2$ map**: `gf4SymplecticEquiv`, weight
   equality (`pauliSymplecticWeight_gf4SymplecticEquiv`), and symplectic inner-product trace
   identity (`symplecticPairing_gf4SymplecticEquiv`).
2. **Calderbank–Rains–Shor–Sloane stabilizer construction** (`\cite[Theorem 2]{Calderbank}`):
   `calderbank_quantum_code_of_hermitianDual_le` (`[[n, 2k - n, \ge d]]_2`) and the Hermitian
   self-dual specialization `calderbank_quantum_code_of_isHermitianSelfDual` (`[[n, 0, \ge d]]_2`).
3. **Dastbasteh–Lisoněk Hermitian self-dual extension** (`\cite[Corollary 3]{DastbastehLisonek}`):
   `dastbasteh_lisonek_selfDual_extension`, extending `[n, k, d]_4` (`C^{\perp_H} \le C`) to a
   Hermitian self-dual `[n + (2k - n), k, \ge d]_4` (and `\ge d + 1` when `d` is odd) code.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 4 (lines 799–805, 956–1023).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Submodule TauCeti _root_.Matrix QuantumCode CodingTheory

section QuantumHelpers

private lemma hammingNorm_append {A : Type*} [Zero A] [DecidableEq A] {m n : ℕ}
    (x : Fin m → A) (y : Fin n → A) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  have hc : Fin.append x y ∘ finSumFinEquiv = Sum.elim x y := Fin.append_comp_sumElim
  rw [← Equiv.hammingNorm_comp finSumFinEquiv (Fin.append x y), hc, hammingNorm_sumElim]

private def appendLinearMap {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {m n : ℕ} (f₁ : V →ₗ[F] (Fin m → F)) (f₂ : V →ₗ[F] (Fin n → F)) :
    V →ₗ[F] (Fin (m + n) → F) where
  toFun v := Fin.append (f₁ v) (f₂ v)
  map_add' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' _ _ := by
    ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;>
      simp [Fin.append_left, Fin.append_right]

private lemma appendLinearMap_injective {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {m n : ℕ} {f₁ : V →ₗ[F] (Fin m → F)} {f₂ : V →ₗ[F] (Fin n → F)}
    (h : Function.Injective f₁) : Function.Injective (appendLinearMap f₁ f₂) := fun _ _ hxy ↦
  h <| funext fun i ↦ by
    simpa [appendLinearMap, Fin.append_left] using congrFun hxy (Fin.castAdd n i)

private lemma range_ne_bot_of_inj {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {C : Submodule F V} (hC : C ≠ ⊥)
    {f : C →ₗ[F] W} (hinj : Function.Injective f) : LinearMap.range f ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  intro hbot; have hm : f ⟨c, hc⟩ ∈ LinearMap.range f := ⟨⟨c, hc⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at hm
  exact hc0 (congrArg Subtype.val (hinj (hm.trans (map_zero f).symm)))

end QuantumHelpers

/-! ### Binary Quantum Stabilizer Bridge and Hermitian Self-Dual Extension -/
section QuantumAndSelfDualBridge

private lemma gf4_card : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
private noncomputable def gf4Root : GaloisField 2 2 :=
  Classical.choose (exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four gf4_card)
private lemma gf4Root_spec : gf4Root ^ 2 + gf4Root + 1 = 0 :=
  Classical.choose_spec (exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four gf4_card)
private lemma gf4_add_self (z : GaloisField 2 2) : z + z = 0 := by
  rw [← two_smul (R := ℕ) z, nsmul_eq_mul, Nat.cast_two,
    two_eq_zero_of_natCard_eq_four gf4_card, zero_mul]

private noncomputable def gf4ScalarEquiv : GaloisField 2 2 ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  let e := (zmodTwoProdAddEquiv gf4_card gf4Root_spec).symm
  LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective

private lemma gf4_trace_eq_zero_iff (z : GaloisField 2 2) :
    Algebra.trace (ZMod 2) (GaloisField 2 2) z = 0 ↔ z ^ 2 = z := by
  have htr := algebraMap_trace_eq_add_sq_of_natCard_eq_four gf4_card z
  refine ⟨fun hz ↦ ?_, fun hsq ↦ (algebraMap (ZMod 2) (GaloisField 2 2)).injective ?_⟩
  · rw [hz, map_zero] at htr; calc z ^ 2 = (z + z) + z ^ 2 := by rw [gf4_add_self, zero_add]
      _ = z + (z + z ^ 2) := add_assoc _ _ _
      _ = z := by rw [← htr, add_zero]
  · rw [htr, hsq, gf4_add_self, map_zero]

private lemma gf4_root_sq_eq : gf4Root ^ 2 = gf4Root + 1 := by
  calc gf4Root ^ 2 = gf4Root ^ 2 + (gf4Root + gf4Root) + 2 := by
        rw [gf4_add_self, two_eq_zero_of_natCard_eq_four gf4_card, add_zero, add_zero]
    _ = (gf4Root ^ 2 + gf4Root + 1) + (gf4Root + 1) := by ring
    _ = gf4Root + 1 := by rw [gf4Root_spec, zero_add]

/-- `ZMod 2`-linear symplectic equivalence
`(Fin n → GaloisField 2 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) × (Fin n → ZMod 2)`
mapping coordinatewise `a + b * ω ↦ (a, b)` where `ω ^ 2 + ω + 1 = 0`. -/
noncomputable def gf4SymplecticEquiv (n : ℕ) :
    (Fin n → GaloisField 2 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) × (Fin n → ZMod 2) where
  toFun x := (fun i ↦ (gf4ScalarEquiv (x i)).1, fun i ↦ (gf4ScalarEquiv (x i)).2)
  invFun ab i := gf4ScalarEquiv.symm (ab.1 i, ab.2 i)
  left_inv x := funext fun i ↦ gf4ScalarEquiv.left_inv (x i)
  right_inv ab := Prod.ext (funext fun i ↦ congrArg Prod.fst (gf4ScalarEquiv.right_inv _))
    (funext fun i ↦ congrArg Prod.snd (gf4ScalarEquiv.right_inv _))
  map_add' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- The symplectic Pauli weight of `gf4SymplecticEquiv n x` equals the Hamming weight of `x`. -/
theorem pauliSymplecticWeight_gf4SymplecticEquiv {n : ℕ}
    (x : Fin n → GaloisField 2 2) :
    let _ := Classical.decEq (GaloisField 2 2)
    pauliSymplecticWeight (gf4SymplecticEquiv n x).1 (gf4SymplecticEquiv n x).2 =
      hammingNorm x := by
  let _ := Classical.decEq (GaloisField 2 2)
  simp only [pauliSymplecticWeight_def, hammingNorm]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  change (gf4ScalarEquiv (x i)).1 ≠ 0 ∨ (gf4ScalarEquiv (x i)).2 ≠ 0 ↔ x i ≠ 0
  rw [← not_and_or, not_iff_not]
  exact (Prod.ext_iff : gf4ScalarEquiv (x i) = (0, 0) ↔ _).symm.trans
    gf4ScalarEquiv.map_eq_zero_iff

/-- The binary symplectic pairing of `gf4SymplecticEquiv n x` and `gf4SymplecticEquiv n y` equals
`Tr_{F_4/F_2}(hermitianInner 2 x y)`. -/
theorem symplecticPairing_gf4SymplecticEquiv {n : ℕ} (x y : Fin n → GaloisField 2 2) :
    symplecticPairing (gf4SymplecticEquiv n x).1 (gf4SymplecticEquiv n x).2
        (gf4SymplecticEquiv n y).1 (gf4SymplecticEquiv n y).2 =
      Algebra.trace (ZMod 2) (GaloisField 2 2) (hermitianInner 2 x y) := by
  have h3 : gf4Root ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero gf4Root_spec
  have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 :=
    (gf4_trace_eq_zero_iff 1).mpr (one_pow 2)
  have htrω : Algebra.trace (ZMod 2) (GaloisField 2 2) gf4Root = 1 :=
    ((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _).resolve_left fun h ↦ one_ne_zero <| by
      calc (1 : GaloisField 2 2) = gf4Root ^ 2 + gf4Root + 1 := by
            rw [(gf4_trace_eq_zero_iff gf4Root).mp h, gf4_add_self, zero_add]
        _ = 0 := gf4Root_spec
  have htr2 : Algebra.trace (ZMod 2) (GaloisField 2 2) (gf4Root ^ 2) = 1 := by
    rw [gf4_root_sq_eq, map_add, htrω, htr1, add_zero]
  have hcoord : ∀ a b a' b' : ZMod 2, Algebra.trace (ZMod 2) (GaloisField 2 2)
      ((zmodTwoProdAddEquiv gf4_card gf4Root_spec (a, b)) ^ 2 *
        zmodTwoProdAddEquiv gf4_card gf4Root_spec (a', b')) = a * b' + b * a' := fun a b a' b' ↦ by
    have hsq : gf4Root * gf4Root = gf4Root ^ 2 := (sq gf4Root).symm
    have h12 : gf4Root * gf4Root ^ 2 = 1 := by rw [← pow_succ', h3]
    have h21 : gf4Root ^ 2 * gf4Root = 1 := by rw [← pow_succ, h3]
    have hpow4 : (gf4Root ^ 2) ^ 2 = gf4Root := by rw [← pow_mul, pow_succ, h3, one_mul]
    have hmul4 : gf4Root ^ 2 * gf4Root ^ 2 = gf4Root := by rw [← sq, hpow4]
    have h00 : zmodTwoProdAddEquiv gf4_card gf4Root_spec (0, 0) = 0 := map_zero _
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
      rcases hc a' with rfl | rfl <;> rcases hc b' with rfl | rfl <;>
      simp [h00, h11, htr1, htrω, htr2, hsq, h12, h21, hpow4, hmul4]
  rw [symplecticPairing_def, dotProduct, dotProduct, hermitianInner_def, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxy : ∀ z : GaloisField 2 2,
      z = zmodTwoProdAddEquiv gf4_card gf4Root_spec (gf4ScalarEquiv z) := fun z ↦ by
    have hsymm : gf4ScalarEquiv.symm (gf4ScalarEquiv z) =
        zmodTwoProdAddEquiv gf4_card gf4Root_spec (gf4ScalarEquiv z) :=
      gf4ScalarEquiv.injective <| by
        rw [gf4ScalarEquiv.apply_symm_apply]
        exact ((zmodTwoProdAddEquiv gf4_card gf4Root_spec).symm_apply_apply _).symm
    rw [← hsymm, gf4ScalarEquiv.symm_apply_apply]
  conv_rhs => rw [hxy (x i), hxy (y i)]
  exact (hcoord _ _ _ _).symm

private noncomputable def pauliHermUnitary {n : ℕ} (a b : Fin n → ZMod 2) :
    unitaryGroup (Fin n → ZMod 2) ℂ :=
  ⟨pauliHermOp a b, mem_unitaryGroup_iff.mpr <| by
    have hc : Complex.I ^ (∑ i : Fin n, (a i * b i).val) *
        star (Complex.I ^ (∑ i : Fin n, (a i * b i).val)) = 1 := by
      rw [star_pow, ← mul_pow]; simp [Complex.I_mul_I]
    rw [pauliHermOp_eq_smul_pauliOp, star_smul, smul_mul_smul_comm, hc, one_smul]
    simp [star_eq_conjTranspose]⟩

private lemma pauliHermOp_eq_pauliPhase {n : ℕ} (a b : Fin n → ZMod 2) :
    ∃ r : ZMod 4, pauliHermOp a b = (Complex.I ^ r.val) • pauliOp a b :=
  ⟨((∑ i : Fin n, (a i * b i).val : ℕ) : ZMod 4), by
    have hp4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    let k := ∑ i : Fin n, (a i * b i).val
    rw [pauliHermOp_eq_smul_pauliOp, ZMod.val_natCast]; change (Complex.I : ℂ) ^ k • _ = _
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hp4, one_pow, mul_one]⟩

private lemma subgroup_closure_comm_involutions_repr {n m : ℕ}
    (U : Fin m → unitaryGroup (Fin n → ZMod 2) ℂ) (hU_sq : ∀ j, (U j) ^ 2 = 1)
    (hU_comm : ∀ i j, U i * U j = U j * U i) :
    let S := Subgroup.closure (Set.range U)
    (∀ V ∈ S, ∃ J : Finset (Fin m), V = Finset.noncommProd J U (fun a _ b _ _ ↦ hU_comm a b)) ∧
    (∀ J : Finset (Fin m), Finset.noncommProd J U (fun a _ b _ _ ↦ hU_comm a b) ∈ S) ∧
    (∀ V W, V ∈ S → W ∈ S → V * W = W * V) := by
  classical
  intro S
  let prodU : Finset (Fin m) → unitaryGroup (Fin n → ZMod 2) ℂ := fun J ↦
    J.noncommProd U fun a _ b _ _ ↦ hU_comm a b
  have pe : prodU ∅ = 1 := Finset.noncommProd_empty U (fun a _ b _ _ ↦ hU_comm a b)
  have pi : ∀ {a} {J : Finset (Fin m)}, a ∉ J → prodU (insert a J) = U a * prodU J :=
    fun ha ↦ Finset.noncommProd_insert_of_notMem _ _ U (fun a _ b _ _ ↦ hU_comm a b) ha
  have hcp : ∀ (J : Finset (Fin m)) (j : Fin m), prodU J * U j = U j * prodU J := fun J j ↦ by
    induction J using Finset.induction_on with
    | empty => simp [pe]
    | @insert a J ha ih => rw [pi ha, mul_assoc, ih, ← mul_assoc, hU_comm a j, mul_assoc]
  have hms : ∀ (J : Finset (Fin m)) (j : Fin m), prodU J * U j = prodU (symmDiff J {j}) := by
    intro J j; rw [show symmDiff J {j} = if j ∈ J then J.erase j else insert j J from by
      ext x; by_cases hj : j ∈ J <;> by_cases hx : x = j <;> simp [hj, hx, Finset.mem_symmDiff]]
    split_ifs with hj
    · conv_lhs => rw [← Finset.insert_erase hj, pi (Finset.notMem_erase j J), mul_assoc, hcp _ j,
        ← mul_assoc, show U j * U j = 1 from by simpa [sq] using hU_sq j, one_mul]
    · rw [pi hj, hcp]
  have hmm : ∀ J₁ J₂ : Finset (Fin m), prodU J₁ * prodU J₂ = prodU (symmDiff J₁ J₂) := by
    intro J₁ J₂; induction J₂ using Finset.induction_on generalizing J₁ with
    | empty => rw [pe, mul_one, show symmDiff J₁ ∅ = J₁ from symmDiff_bot J₁]
    | @insert a J₂ ha ih =>
      rw [pi ha, ← mul_assoc, hcp J₁ a, mul_assoc, ih (J₁ := J₁), ← hcp _ a, hms, symmDiff_assoc,
        show symmDiff J₂ {a} = insert a J₂ by
          ext x; by_cases hx : x = a <;> simp [hx, ha, Finset.mem_symmDiff]]
  have hmem : ∀ J : Finset (Fin m), prodU J ∈ S := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => rw [pe]; exact S.one_mem
    | @insert a J ha ih => rw [pi ha]; exact S.mul_mem (Subgroup.subset_closure ⟨a, rfl⟩) ih
  let H : Subgroup (unitaryGroup (Fin n → ZMod 2) ℂ) :=
    { carrier := {V | ∃ J, V = prodU J}, one_mem' := ⟨∅, pe.symm⟩,
      mul_mem' := fun ⟨J₁, h1⟩ ⟨J₂, h2⟩ ↦ ⟨symmDiff J₁ J₂, h1 ▸ h2 ▸ hmm J₁ J₂⟩,
      inv_mem' := fun ⟨J, hJ⟩ ↦ ⟨J, inv_eq_iff_mul_eq_one.mpr <| by
        rw [hJ, hmm, symmDiff_self, Finset.bot_eq_empty, pe]⟩ }
  have hle : S ≤ H := (Subgroup.closure_le H).mpr fun _ hx ↦
    let ⟨j, hj⟩ := hx; ⟨{j}, hj ▸ by simp [prodU]⟩
  refine ⟨fun V hV ↦ hle hV, hmem, fun V W hV hW ↦ ?_⟩
  obtain ⟨J₁, rfl⟩ := hle hV; obtain ⟨J₂, rfl⟩ := hle hW; rw [hmm, hmm, symmDiff_comm]

private lemma zmod2_basis_sum_repr {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) V) (J : Finset (Fin m)) (k : Fin m) :
    b.repr (∑ j ∈ J, b j) k = if k ∈ J then 1 else 0 := by
  rw [map_sum, Finset.sum_apply']; split_ifs with hk
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [b.repr_self, hjk]) (fun h ↦ (h hk).elim)]
    simp [b.repr_self]
  · exact Finset.sum_eq_zero fun j hj ↦ by simp [b.repr_self, show j ≠ k from fun h ↦ hk (h ▸ hj)]

private lemma zmod2_basis_subset {n m : ℕ} {Cd2 : Submodule (ZMod 2) (Fin n → GaloisField 2 2)}
    (b : Module.Basis (Fin m) (ZMod 2) Cd2) {z : Fin n → GaloisField 2 2} (hz : z ∈ Cd2) :
    ∃ J : Finset (Fin m), z = ∑ j ∈ J, (b j : Fin n → GaloisField 2 2) := by
  let v : Cd2 := ⟨z, hz⟩; let J := Finset.univ.filter (fun j ↦ b.repr v j = 1); refine ⟨J, ?_⟩
  have hv : v = ∑ j ∈ J, b j := by
    conv_lhs => rw [← b.sum_repr v]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ b.repr v j = 1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.repr v j = 1), b.repr v j • b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _).resolve_right
          (Finset.mem_filter.mp hj).2, zero_smul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, one_smul]
  simpa only [Submodule.coe_sum] using congrArg Subtype.val hv

private lemma stabilizer_of_hermitian_selfOrthogonal_subcode {n : ℕ}
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) (C : LinearCode (GaloisField 2 2) (Fin n))
    (hle : hermitianDual 2 hq4 C ≤ C) :
    ∃ S : Subgroup (unitaryGroup (Fin n → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Nat.card S = 2 ^ (2 * Module.finrank (GaloisField 2 2) (hermitianDual 2 hq4 C)) ∧
      (∀ W : pauliGroup (Fin n),
        W ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup (Fin n)) : Set (pauliGroup (Fin n))) ↔
          (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W) ∈ C) ∧
      (∀ W : pauliGroup (Fin n),
        W ∈ Subgroup.center (pauliGroup (Fin n)) ⊔ S.subgroupOf (pauliGroup (Fin n)) ↔
          (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W) ∈ hermitianDual 2 hq4 C) := by
  classical
  let Cd := hermitianDual 2 hq4 C
  let Cd2 : Submodule (ZMod 2) (Fin n → GaloisField 2 2) := Cd.restrictScalars (ZMod 2)
  let m := Module.finrank (ZMod 2) Cd2
  have hm_eq : m = 2 * Module.finrank (GaloisField 2 2) Cd := by
    let eCd : Cd2 ≃ₗ[ZMod 2] Cd := ⟨⟨⟨(·), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, (·), fun _ ↦ rfl,
      fun _ ↦ rfl⟩
    have hmul := Module.finrank_mul_finrank (ZMod 2) (GaloisField 2 2) Cd
    rw [← eCd.finrank_eq, GaloisField.finrank 2 (by decide)] at hmul; change m = _; omega
  let b := Module.finBasis (ZMod 2) Cd2
  let U : Fin m → unitaryGroup (Fin n → ZMod 2) ℂ := fun j ↦
    pauliHermUnitary (gf4SymplecticEquiv n (b j : Fin n → GaloisField 2 2)).1
      (gf4SymplecticEquiv n (b j : Fin n → GaloisField 2 2)).2
  have hU_grp : ∀ j, U j ∈ pauliGroup (Fin n) := fun j ↦
    let ⟨r, hr⟩ := pauliHermOp_eq_pauliPhase _ _; mem_pauliGroup_iff.mpr ⟨r, _, _, hr⟩
  have hU_repr : ∀ j, pauliSymplecticRepr ⟨U j, hU_grp j⟩ =
      gf4SymplecticEquiv n (b j : Fin n → GaloisField 2 2) := fun j ↦ by
    rw [pauliSymplecticRepr_eq_iff]; exact pauliHermOp_eq_pauliPhase _ _
  have hU_sq : ∀ j, (U j) ^ 2 = 1 := fun j ↦
    Subtype.ext <| by rw [sq, Submonoid.coe_mul]; exact pauliHermOp_mul_self _ _
  have hCd_so : IsHermitianSelfOrthogonal 2 hq4 Cd := by
    rwa [isHermitianSelfOrthogonal_def, hermitianDual_hermitianDual]
  have hU_comm : ∀ i j, U i * U j = U j * U i := fun i j ↦
    congrArg Subtype.val ((mem_pauliGroup_comm_iff ⟨U i, hU_grp i⟩ ⟨U j, hU_grp j⟩).mpr <| by
      rw [hU_repr, hU_repr, symplecticPairing_gf4SymplecticEquiv,
        (isHermitianSelfOrthogonal_iff hq4).mp hCd_so _ (b i).2 _ (b j).2, map_zero]).eq
  let prodU : Finset (Fin m) → unitaryGroup (Fin n → ZMod 2) ℂ := fun J ↦
    J.noncommProd U fun a _ b _ _ ↦ hU_comm a b
  let S := Subgroup.closure (Set.range U)
  obtain ⟨hS_mem_prod, hS_prod_mem, hS_comm⟩ :=
    subgroup_closure_comm_involutions_repr U hU_sq hU_comm
  have hS_le : S ≤ pauliGroup (Fin n) :=
    Subgroup.closure_le _ |>.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hU_grp j
  have hprod_repr : ∀ J : Finset (Fin m),
      pauliSymplecticRepr ⟨prodU J, hS_le (hS_prod_mem J)⟩ =
        gf4SymplecticEquiv n (∑ j ∈ J, (b j : Fin n → GaloisField 2 2)) := by
    intro J; induction J using Finset.induction_on with
    | empty =>
      have h0 : prodU ∅ = 1 := Finset.noncommProd_empty U (fun a _ b _ _ ↦ hU_comm a b)
      rw [show (⟨prodU ∅, hS_le (hS_prod_mem ∅)⟩ : pauliGroup (Fin n)) = 1 from Subtype.ext h0,
        pauliSymplecticRepr_one, Finset.sum_empty, map_zero]
      rfl
    | @insert a J ha ih =>
      have hi : prodU (insert a J) = U a * prodU J :=
        Finset.noncommProd_insert_of_notMem _ _ U (fun x _ y _ _ ↦ hU_comm x y) ha
      rw [show (⟨prodU (insert a J), hS_le (hS_prod_mem _)⟩ : pauliGroup (Fin n)) =
          ⟨U a, hU_grp a⟩ * ⟨prodU J, hS_le (hS_prod_mem J)⟩ from Subtype.ext hi,
        pauliSymplecticRepr_mul, ih, hU_repr, ← map_add, Finset.sum_insert ha]
  have hsum_inj : ∀ J₁ J₂ : Finset (Fin m),
      (∑ j ∈ J₁, (b j : Fin n → GaloisField 2 2)) = ∑ j ∈ J₂, (b j : Fin n → GaloisField 2 2) →
      J₁ = J₂ := fun J₁ J₂ hval ↦ by
    have hsub : (∑ j ∈ J₁, b j) = ∑ j ∈ J₂, b j := Subtype.ext (by simpa using hval)
    ext k; have hk := (zmod2_basis_sum_repr b J₁ k).symm.trans
      (congrArg (fun v ↦ b.repr v k) hsub) |>.trans (zmod2_basis_sum_repr b J₂ k)
    by_cases h1 : k ∈ J₁ <;> by_cases h2 : k ∈ J₂ <;> simp_all
  have hprod_inj : Function.Injective prodU := fun J₁ J₂ heq ↦ hsum_inj J₁ J₂ <|
    (gf4SymplecticEquiv n).injective <| by
      have hsub : (⟨prodU J₁, hS_le (hS_prod_mem J₁)⟩ : pauliGroup (Fin n)) =
          ⟨prodU J₂, hS_le (hS_prod_mem J₂)⟩ := Subtype.ext heq
      have hpr := congrArg pauliSymplecticRepr hsub
      rwa [hprod_repr J₁, hprod_repr J₂] at hpr
  have hneg1 : negOneUnitary (Fin n) ∉ S := fun hmem ↦ by
    obtain ⟨J, hJ⟩ := hS_mem_prod _ hmem; change negOneUnitary (Fin n) = prodU J at hJ
    have hrepr : pauliSymplecticRepr ⟨prodU J, hS_le (hS_prod_mem J)⟩ = (0, 0) := by
      rw [pauliSymplecticRepr_eq_iff]; refine ⟨2, ?_⟩
      change (prodU J).1 = (Complex.I ^ (2 : ZMod 4).val) • pauliOp 0 0
      rw [← hJ, coe_negOneUnitary, show (2 : ZMod 4).val = 2 by rfl, Complex.I_sq,
        pauliOp_zero_zero, neg_smul, one_smul]
    have hJ0 : J = ∅ := hsum_inj J ∅ <| (gf4SymplecticEquiv n).injective <| by
      rw [← hprod_repr J, hrepr, Finset.sum_empty, map_zero]; rfl
    have h0 : prodU ∅ = 1 := Finset.noncommProd_empty U (fun a _ b _ _ ↦ hU_comm a b)
    rw [hJ0, h0] at hJ
    have h00 := congr_fun₂ (congrArg Subtype.val hJ) 0 0; simp at h00; norm_num at h00
  have hS_stab : IsStabilizerSubgroup S := ⟨hS_le, fun V hV W hW ↦ hS_comm V W hV hW, hneg1⟩
  have hS_card : Nat.card S = 2 ^ (2 * Module.finrank (GaloisField 2 2) Cd) := by
    have hset : (S : Set (unitaryGroup (Fin n → ZMod 2) ℂ)) = Set.range prodU :=
      Set.ext fun _ ↦ ⟨fun hV ↦ let ⟨J, hJ⟩ := hS_mem_prod _ hV; ⟨J, hJ.symm⟩,
        fun ⟨J, hJ⟩ ↦ hJ ▸ hS_prod_mem J⟩
    change Nat.card (S : Set (unitaryGroup (Fin n → ZMod 2) ℂ)) = _
    rw [← hm_eq, hset, Nat.card_range_of_injective hprod_inj, Nat.card_eq_fintype_card,
      Fintype.card_finset, Fintype.card_fin]
  have hW_repr : ∀ W : pauliGroup (Fin n), pauliSymplecticRepr W =
      gf4SymplecticEquiv n ((gf4SymplecticEquiv n).symm (pauliSymplecticRepr W)) :=
    fun W ↦ ((gf4SymplecticEquiv n).apply_symm_apply _).symm
  refine ⟨S, hS_stab, hS_card, fun W ↦ ?_, fun W ↦ ?_⟩
  · set x := (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W)
    rw [hS_stab.mem_normalizer_iff_commute]; refine ⟨fun hcomm ↦ ?_, fun hxC V hV ↦ ?_⟩
    · rw [← hermitianDual_hermitianDual hq4 C, mem_hermitianDual]
      have hcomm_y : ∀ z ∈ Cd,
          Algebra.trace (ZMod 2) (GaloisField 2 2) (hermitianInner 2 x z) = 0 := fun z hzCd ↦ by
        obtain ⟨J, hz_sum⟩ := zmod2_basis_subset b hzCd
        have hCW : Commute W ⟨prodU J, hS_le (hS_prod_mem J)⟩ :=
          Subtype.ext (hcomm (prodU J) (hS_prod_mem J))
        rwa [mem_pauliGroup_comm_iff, hW_repr W, hprod_repr J, ← hz_sum,
          symplecticPairing_gf4SymplecticEquiv] at hCW
      intro y hyCd
      have h1 := hcomm_y y hyCd; have h2 := hcomm_y (gf4Root • y) (Cd.smul_mem gf4Root hyCd)
      rw [hermitianInner_smul_right] at h2; rw [gf4_trace_eq_zero_iff] at h1 h2
      have hω_ne : gf4Root ^ 2 ≠ gf4Root := fun heq ↦ one_ne_zero <| by
        calc (1 : GaloisField 2 2) = (gf4Root + gf4Root) + 1 := by rw [gf4_add_self, zero_add]
          _ = gf4Root ^ 2 + gf4Root + 1 := by rw [heq]
          _ = 0 := gf4Root_spec
      rw [mul_pow, h1] at h2
      exact (mul_eq_zero.mp (by rw [sub_mul, h2, sub_self])).resolve_left (sub_ne_zero.mpr hω_ne)
    · obtain ⟨J, rfl⟩ := hS_mem_prod V hV
      refine congrArg Subtype.val ((mem_pauliGroup_comm_iff W
        ⟨prodU J, hS_le (hS_prod_mem J)⟩).mpr ?_).eq
      rw [hW_repr W, hprod_repr J, symplecticPairing_gf4SymplecticEquiv,
        (mem_hermitianDual hq4).mp (by simpa [Cd, hermitianDual_hermitianDual] using hxC) _
          (Cd.sum_mem fun j _ ↦ (b j).2), map_zero]
  · set x := (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W)
    rw [mem_center_sup_subgroupOf_iff]; refine ⟨?_, fun hxCd ↦ ?_⟩
    · rintro ⟨r, V, hV, hWV⟩; obtain ⟨J, rfl⟩ := hS_mem_prod V hV
      let V' : pauliGroup (Fin n) := ⟨prodU J, hS_le (hS_prod_mem J)⟩
      have hW' : W = ⟨pauliPhaseUnitary (Fin n) r, pauliPhaseUnitary_mem_pauliGroup r⟩ * V' :=
        Subtype.ext <| Subtype.ext <| by
          rw [Submonoid.coe_mul]; change W.1.1 = ((Complex.I ^ r.val) • 1) * V'.1.1
          rw [hWV, smul_mul_assoc, one_mul]
      have hrepr_eq : gf4SymplecticEquiv n x =
          gf4SymplecticEquiv n (∑ j ∈ J, (b j : Fin n → GaloisField 2 2)) := by
        rw [← hW_repr W, hW', pauliSymplecticRepr_mul, pauliSymplecticRepr_pauliPhase,
          show (0, 0) + pauliSymplecticRepr V' = pauliSymplecticRepr V' from
            Prod.ext (zero_add _) (zero_add _)]
        exact hprod_repr J
      rw [(gf4SymplecticEquiv n).injective hrepr_eq]; exact Cd.sum_mem fun j _ ↦ (b j).2
    · obtain ⟨J, hx_sum⟩ := zmod2_basis_subset b hxCd
      let V' : pauliGroup (Fin n) := ⟨prodU J, hS_le (hS_prod_mem J)⟩
      have hWV_cent : W * V'⁻¹ ∈ Subgroup.center (pauliGroup (Fin n)) := by
        have hVinv : pauliSymplecticRepr V'⁻¹ = -(pauliSymplecticRepr V') := by
          apply eq_neg_of_add_eq_zero_left
          rw [← pauliSymplecticRepr_mul, inv_mul_cancel, pauliSymplecticRepr_one]
          rfl
        rw [mem_center_pauliGroup_iff, pauliSymplecticRepr_mul, hVinv, hW_repr W, hprod_repr J]
        change gf4SymplecticEquiv n x +
            -gf4SymplecticEquiv n (∑ j ∈ J, (b j : Fin n → GaloisField 2 2)) = _
        rw [hx_sum, add_neg_cancel]; rfl
      obtain ⟨r, hr⟩ := mem_center_pauliGroup_iff_exists_phase.mp hWV_cent
      refine ⟨r, prodU J, hS_prod_mem J, ?_⟩
      have hW_mul : W.1.1 = (W * V'⁻¹).1.1 * V'.1.1 := by
        conv_lhs => rw [(inv_mul_cancel_right W V').symm, Subgroup.coe_mul, Submonoid.coe_mul]
      rw [hW_mul, hr, smul_mul_assoc, Matrix.one_mul]

private lemma hammingMinDist_le_pauliWeight_of_mem_C {n : ℕ}
    {C : LinearCode (GaloisField 2 2) (Fin n)} {W : pauliGroup (Fin n)}
    (hmem : (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W) ∈ C)
    (hne : (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W) ≠ 0) :
    let _ := Classical.decEq (GaloisField 2 2)
    (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≤ pauliWeight W := by
  let _ := Classical.decEq (GaloisField 2 2)
  rw [pauliWeight_def, ← (gf4SymplecticEquiv n).apply_symm_apply (pauliSymplecticRepr W),
    pauliSymplecticWeight_gf4SymplecticEquiv]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hmem hne

/-- **Calderbank–Rains–Shor–Sloane Theorem (`\cite[Theorem 2]{Calderbank}`)**:
If `C : LinearCode (GaloisField 2 2) (Fin n)` strictly contains its Hermitian dual
`Submodule.hermitianDual 2 hq4 C < C`, then there exists a binary stabilizer subgroup
`S ≤ unitaryGroup (Fin n → ZMod 2) ℂ` encoding `2 * Module.finrank _ C - n` logical qubits
with stabilizer minimum distance at least `(C : Set _).hammingMinDist`. -/
theorem calderbank_quantum_code_of_hermitianDual_le {n : ℕ}
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) (C : LinearCode (GaloisField 2 2) (Fin n))
    (hstrict : hermitianDual 2 hq4 C < C) :
    let _ := Classical.decEq (GaloisField 2 2)
    ∃ S : Subgroup (unitaryGroup (Fin n → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Module.finrank ℂ (stabilizerCodespace S) =
        2 ^ (2 * Module.finrank (GaloisField 2 2) C - n) ∧
      (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≤ stabilizerMinDist S := by
  let _ := Classical.decEq (GaloisField 2 2)
  classical
  obtain ⟨S, hS_stab, hS_card, hnorm_iff, hcent_iff⟩ :=
    stabilizer_of_hermitian_selfOrthogonal_subcode hq4 C hstrict.le
  have hdim_sum := finrank_add_finrank_hermitianDual hq4 C; rw [Fintype.card_fin] at hdim_sum
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt hstrict
  have hfin_eq : Module.finrank ℂ (stabilizerCodespace S) =
      2 ^ (2 * Module.finrank (GaloisField 2 2) C - n) := by
    have hmul := natCard_mul_finrank_stabilizerCodespace hS_stab
    rw [hS_card, Fintype.card_fin] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _)
      (hmul.trans (by rw [← pow_add]; congr 1; omega))
  obtain ⟨x₀, hx₀C, hx₀_not⟩ := IsConcreteLE.exists_of_lt hstrict
  let W₀ : pauliGroup (Fin n) := ⟨pauliOpUnitary (gf4SymplecticEquiv n x₀).1
    (gf4SymplecticEquiv n x₀).2, pauliOpUnitary_mem_pauliGroup _ _⟩
  have hW₀_repr : (gf4SymplecticEquiv n).symm (pauliSymplecticRepr W₀) = x₀ := by simp [W₀]
  refine ⟨S, hS_stab, hfin_eq, (le_stabilizerMinDist_iff
    ⟨W₀, (hnorm_iff W₀).mpr (by rwa [hW₀_repr]), by rwa [hcent_iff W₀, hW₀_repr]⟩).mpr ?_⟩
  exact fun W hW_norm hW_not ↦ hammingMinDist_le_pauliWeight_of_mem_C ((hnorm_iff W).mp hW_norm)
    fun h0 ↦ hW_not ((hcent_iff W).mpr (by rw [h0]; exact zero_mem _))

/-- **Calderbank–Rains–Shor–Sloane Theorem (Hermitian self-dual case, `[[n, 0, d]]_2`)**:
If `C : LinearCode (GaloisField 2 2) (Fin n)` is Hermitian self-dual, then there exists a binary
stabilizer subgroup `S ≤ unitaryGroup (Fin n → ZMod 2) ℂ` with `dim stabilizerCodespace S = 1`,
`N(S) = Z(pauliGroup (Fin n)) ⊔ S`, and every non-scalar `W ∈ S` (equivalently `W ∈ N(S) \ Z`)
having `pauliWeight W ≥ (C : Set _).hammingMinDist`. -/
theorem calderbank_quantum_code_of_isHermitianSelfDual {n : ℕ}
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) (C : LinearCode (GaloisField 2 2) (Fin n))
    (hsd : IsHermitianSelfDual 2 hq4 C) :
    let _ := Classical.decEq (GaloisField 2 2)
    ∃ S : Subgroup (unitaryGroup (Fin n → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧
      Module.finrank ℂ (stabilizerCodespace S) = 1 ∧
      (∀ W : pauliGroup (Fin n),
        W ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup (Fin n)) : Set (pauliGroup (Fin n))) ↔
          W ∈ Subgroup.center (pauliGroup (Fin n)) ⊔ S.subgroupOf (pauliGroup (Fin n))) ∧
      (∀ W : pauliGroup (Fin n),
        W ∈ Subgroup.normalizer (S.subgroupOf (pauliGroup (Fin n)) : Set (pauliGroup (Fin n))) →
        W ∉ Subgroup.center (pauliGroup (Fin n)) →
        (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≤ pauliWeight W) := by
  let _ := Classical.decEq (GaloisField 2 2)
  classical
  obtain ⟨S, hS_stab, hS_card, hnorm_iff, hcent_iff⟩ :=
    stabilizer_of_hermitian_selfOrthogonal_subcode hq4 C hsd.hermitianDual_eq.le
  have htwo := hsd.two_mul_finrank_eq_card; rw [Fintype.card_fin] at htwo
  have hfin_eq : Module.finrank ℂ (stabilizerCodespace S) = 1 := by
    have hmul := natCard_mul_finrank_stabilizerCodespace hS_stab
    rw [hS_card, hsd.hermitianDual_eq, htwo, Fintype.card_fin] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) (hmul.trans (mul_one _).symm)
  refine ⟨S, hS_stab, hfin_eq, fun W ↦ by rw [hnorm_iff, hcent_iff, hsd.hermitianDual_eq],
    fun W hW_norm hW_nc ↦ hammingMinDist_le_pauliWeight_of_mem_C ((hnorm_iff W).mp hW_norm)
      fun hx0 ↦ hW_nc <| by
        rw [mem_center_pauliGroup_iff]
        have hz : gf4SymplecticEquiv n ((gf4SymplecticEquiv n).symm (pauliSymplecticRepr W)) =
            (0, 0) := by rw [hx0, map_zero]; rfl
        exact ((gf4SymplecticEquiv n).apply_symm_apply _).symm.trans hz⟩

private lemma hermitianInner_sum_right {n : ℕ} {ι : Type*} (u : Fin n → GaloisField 2 2)
    (s : Finset ι) (g : ι → Fin n → GaloisField 2 2) :
    hermitianInner 2 u (∑ k ∈ s, g k) = ∑ k ∈ s, hermitianInner 2 u (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hermitianInner_add_right, ih, Finset.sum_insert ha]

private lemma hermitianInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Fin n → GaloisField 2 2) (v : Fin n → GaloisField 2 2) :
    hermitianInner 2 (∑ k ∈ s, g k) v = ∑ k ∈ s, hermitianInner 2 (g k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hermitianInner_zero_left (q := 2) gf4_card]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, hermitianInner_add_left gf4_card, ih, Finset.sum_insert ha]

private lemma exists_hermitianOrthonormal_of_nondegenerate {n : ℕ}
    (W : LinearCode (GaloisField 2 2) (Fin n))
    (hnondeg : ∀ u ∈ W, u ≠ 0 → ∃ v ∈ W, hermitianInner 2 u v ≠ 0) :
    ∀ m : ℕ, m = Module.finrank (GaloisField 2 2) W →
      ∃ e : Fin m → (Fin n → GaloisField 2 2),
        (∀ i, e i ∈ W) ∧ (∀ i j, hermitianInner 2 (e i) (e j) = if i = j then 1 else 0) := by
  intro m; induction m generalizing W with
  | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    have hsf : ∀ v : Fin n → GaloisField 2 2, hermitianInner 2 v v = 0 ∨ hermitianInner 2 v v = 1 :=
      fun v ↦ (em (hermitianInner 2 v v = 0)).imp_right fun h0 ↦ mul_right_cancel₀ h0
        (by rw [← sq, hermitianInner_self_pow_eq gf4_card v, one_mul])
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hm; omega
    obtain ⟨u₀, hu₀W, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    have hex_unit : ∃ u ∈ W, hermitianInner 2 u u = 1 := by
      rcases hsf u₀ with h0 | h1
      · obtain ⟨v₀, hv₀W, huv⟩ := hnondeg u₀ hu₀W hu₀_ne
        let v := (hermitianInner 2 u₀ v₀)⁻¹ • v₀
        have hvW : v ∈ W := W.smul_mem _ hv₀W
        have huv1 : hermitianInner 2 u₀ v = 1 := by
          rw [hermitianInner_smul_right, inv_mul_cancel₀ huv]
        rcases hsf v with hv0 | hv1
        · refine ⟨u₀ + gf4Root • v, W.add_mem hu₀W (W.smul_mem gf4Root hvW), ?_⟩
          have hvu1 : hermitianInner 2 v u₀ = 1 := by
            rw [hermitianInner_symm gf4_card u₀ v, huv1, one_pow]
          rw [hermitianInner_add_left gf4_card, hermitianInner_add_right,
            hermitianInner_add_right, h0, hermitianInner_smul_right, huv1, mul_one,
            hermitianInner_smul_left, hvu1, mul_one, gf4_root_sq_eq, hermitianInner_smul_left,
            hermitianInner_smul_right, hv0, mul_zero, mul_zero]
          calc 0 + gf4Root + (gf4Root + 1 + 0) = (gf4Root + gf4Root) + 1 := by ring
            _ = 1 := by rw [gf4_add_self, zero_add]
        · exact ⟨v, hvW, hv1⟩
      · exact ⟨u₀, hu₀W, h1⟩
    obtain ⟨u, huW, huu⟩ := hex_unit
    let φ : W →ₗ[GaloisField 2 2] GaloisField 2 2 :=
      ⟨⟨fun w ↦ hermitianInner 2 u (w : Fin n → GaloisField 2 2),
        fun x y ↦ hermitianInner_add_right 2 u x.1 y.1⟩, fun _ _ ↦ by simp⟩
    let W' : LinearCode (GaloisField 2 2) (Fin n) := (LinearMap.ker φ).map W.subtype
    have hW'_le : W' ≤ W := Submodule.map_subtype_le W (LinearMap.ker φ)
    have hker_dim : m = Module.finrank (GaloisField 2 2) W' := by
      have hr : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦ ⟨a • ⟨u, huW⟩, by simp [φ, huu]⟩
      have hrn := φ.finrank_range_add_finrank_ker
      rw [hr, finrank_top, Module.finrank_self, ← hm] at hrn
      rw [Submodule.finrank_map_subtype_eq]; omega
    have hW'_nondeg : ∀ x ∈ W', x ≠ 0 → ∃ y ∈ W', hermitianInner 2 x y ≠ 0 := by
      intro x hxW' hx0; obtain ⟨y, hyW, hxy⟩ := hnondeg x (hW'_le hxW') hx0
      let α := hermitianInner 2 u y
      have hy'_ker : (⟨y - α • u, W.sub_mem hyW (W.smul_mem α huW)⟩ : W) ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]; change hermitianInner 2 u (y - α • u) = 0
        rw [hermitianInner_sub_right, hermitianInner_smul_right, huu, mul_one, sub_self]
      have hxu : hermitianInner 2 x u = 0 := by
        obtain ⟨⟨x₁, _⟩, hx₁_ker, rfl⟩ := hxW'
        exact (hermitianInner_eq_zero_comm gf4_card u x₁).mp hx₁_ker
      refine ⟨y - α • u, ⟨_, hy'_ker, rfl⟩, ?_⟩
      rwa [hermitianInner_sub_right, hermitianInner_smul_right, hxu, mul_zero, sub_zero]
    obtain ⟨e', he'W', he'_ortho⟩ := ih W' hW'_nondeg hker_dim
    have h0j : ∀ j', hermitianInner 2 u (e' j') = 0 := fun j' ↦ by
      obtain ⟨⟨v, _⟩, hv_ker, hv_eq⟩ := he'W' j'; exact hv_eq ▸ (LinearMap.mem_ker.mp hv_ker)
    refine ⟨Fin.cons u e', Fin.cases huW (fun j ↦ hW'_le (he'W' j)), fun i j ↦ ?_⟩
    refine Fin.cases (fun j ↦ Fin.cases (by simp [huu])
        (fun j' ↦ by simp [h0j j', (Fin.succ_ne_zero j').symm]) j)
      (fun i' j ↦ Fin.cases (by simpa [Fin.succ_ne_zero] using
          (hermitianInner_eq_zero_comm gf4_card _ _).mp (h0j i'))
        (fun j' ↦ by simpa [Fin.succ_inj] using he'_ortho i' j') j) i j

/-- **Dastbasteh–Lisoněk Hermitian self-dual extension**
(`\cite[Corollary 3]{DastbastehLisonek}`):
Given a Hermitian dual-containing code `C : LinearCode (GaloisField 2 2) (Fin n)` with
`m = Module.finrank _ C - Module.finrank _ (Submodule.hermitianDual 2 hq4 C)` (`= 2 * k - n`),
there exists a Hermitian self-dual code `E : LinearCode (GaloisField 2 2) (Fin (n + m))` of
dimension `Module.finrank _ C` and minimum distance at least `(C : Set _).hammingMinDist`;
moreover, when `(C : Set _).hammingMinDist` is odd, every codeword of `E` has even weight so
`(C : Set _).hammingMinDist + 1 ≤ (E : Set _).hammingMinDist`. -/
theorem dastbasteh_lisonek_selfDual_extension {n : ℕ}
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) (C : LinearCode (GaloisField 2 2) (Fin n))
    (hle : hermitianDual 2 hq4 C ≤ C) :
    let _ := Classical.decEq (GaloisField 2 2)
    let m := Module.finrank (GaloisField 2 2) C -
      Module.finrank (GaloisField 2 2) (hermitianDual 2 hq4 C)
    ∃ E : LinearCode (GaloisField 2 2) (Fin (n + m)),
      IsHermitianSelfDual 2 hq4 E ∧
      Module.finrank (GaloisField 2 2) E = Module.finrank (GaloisField 2 2) C ∧
      (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≤
        (E : Set (Fin (n + m) → GaloisField 2 2)).hammingMinDist ∧
      (Odd (C : Set (Fin n → GaloisField 2 2)).hammingMinDist →
        (C : Set (Fin n → GaloisField 2 2)).hammingMinDist + 1 ≤
          (E : Set (Fin (n + m) → GaloisField 2 2)).hammingMinDist) := by
  intro _ m
  classical
  let Cd := hermitianDual 2 hq4 C
  let Cd_sub : Submodule (GaloisField 2 2) C := Cd.comap C.subtype
  obtain ⟨W_sub, hW_compl⟩ := Submodule.exists_isCompl Cd_sub
  let W : LinearCode (GaloisField 2 2) (Fin n) := W_sub.map C.subtype
  have hW_le_C : W ≤ C := Submodule.map_subtype_le C W_sub
  have hW_disj : Disjoint Cd W := disjoint_iff.mpr <| by
    ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxCd, ⟨⟨y, hyC⟩, hyW, hy_eq⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨zero_mem _, zero_mem _⟩⟩
    have hy_eq' : y = x := hy_eq
    have hbot : (⟨y, hyC⟩ : C) ∈ Cd_sub ⊓ W_sub := ⟨by change y ∈ Cd; rwa [hy_eq'], hyW⟩
    rw [hW_compl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hy_eq'.symm.trans (congrArg Subtype.val hbot)
  have hCW_eq : Cd ⊔ W = C := le_antisymm (sup_le hle hW_le_C) fun x hxC ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (hW_compl.codisjoint.eq_top ▸ (Submodule.mem_top : (⟨x, hxC⟩ : C) ∈ ⊤))
    exact Submodule.mem_sup.mpr ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hm_eq : m = Module.finrank (GaloisField 2 2) W := by
    have hCd_dim : Module.finrank (GaloisField 2 2) Cd_sub =
        Module.finrank (GaloisField 2 2) Cd := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_of_le_right hle]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Cd_sub W_sub
    rw [hW_compl.codisjoint.eq_top, hW_compl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      hCd_dim] at hsup
    rw [show m = Module.finrank (GaloisField 2 2) C -
        Module.finrank (GaloisField 2 2) Cd from rfl, hsup, Nat.add_sub_cancel_left,
      ← Submodule.finrank_map_subtype_eq C W_sub]
  have hW_nondeg : ∀ u ∈ W, u ≠ 0 → ∃ v ∈ W, hermitianInner 2 u v ≠ 0 := by
    intro u huW hu0
    have hu_not : u ∉ Cd := fun huCd ↦ hu0 <| by
      have hmem : u ∈ Cd ⊓ W := ⟨huCd, huW⟩; rwa [hW_disj.eq_bot, Submodule.mem_bot] at hmem
    rw [mem_hermitianDual] at hu_not; push Not at hu_not
    obtain ⟨w, hwC, huw⟩ := hu_not
    obtain ⟨w₁, hw₁Cd, w₂, hw₂W, rfl⟩ := Submodule.mem_sup.mp (hCW_eq.symm ▸ hwC)
    refine ⟨w₂, hw₂W, ?_⟩
    rwa [hermitianInner_add_right, (mem_hermitianDual' hq4).mp hw₁Cd u (hW_le_C huW), zero_add]
      at huw
  obtain ⟨e, heW, he_ortho⟩ := exists_hermitianOrthonormal_of_nondegenerate W hW_nondeg m hm_eq
  let innerMap : C →ₗ[GaloisField 2 2] (Fin m → GaloisField 2 2) :=
    ⟨⟨fun c j ↦ hermitianInner 2 (e j) (c : Fin n → GaloisField 2 2),
      fun _ _ ↦ funext fun _ ↦ hermitianInner_add_right _ _ _ _⟩,
      fun _ _ ↦ funext fun _ ↦ by simp⟩
  let f := appendLinearMap C.subtype innerMap
  have hf_inj : Function.Injective f := appendLinearMap_injective Subtype.val_injective
  let E : LinearCode (GaloisField 2 2) (Fin (n + m)) := LinearMap.range f
  have hE_dim : Module.finrank (GaloisField 2 2) E = Module.finrank (GaloisField 2 2) C :=
    LinearMap.finrank_range_of_inj hf_inj
  have h_ortho_eval : ∀ (j : Fin m) (γ : Fin m → GaloisField 2 2),
      hermitianInner 2 (e j) (∑ k : Fin m, γ k • e k) = γ j := fun j γ ↦ by
    rw [hermitianInner_sum_right]; simp_rw [hermitianInner_smul_right, he_ortho]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (hkj h.symm).elim), mul_zero])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp
  have hW_span : ∀ v ∈ W, ∃ α : Fin m → GaloisField 2 2, v = ∑ j : Fin m, α j • e j := by
    have he_li : LinearIndependent (GaloisField 2 2) (fun j : Fin m ↦ (⟨e j, heW j⟩ : W)) := by
      rw [Fintype.linearIndependent_iff]; intro α hα i
      have hin := congrArg (hermitianInner 2 (e i))
        (by simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
          congrArg Subtype.val hα : (∑ j : Fin m, α j • e j) = 0)
      rwa [h_ortho_eval i α, hermitianInner_zero_right] at hin
    have hsp : Submodule.span (GaloisField 2 2) (Set.range fun j : Fin m ↦ (⟨e j, heW j⟩ : W)) =
        ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card he_li, Fintype.card_fin, hm_eq])
    intro v hvW
    obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun _).mp
      (hsp ▸ (Submodule.mem_top : (⟨v, hvW⟩ : W) ∈ ⊤))
    exact ⟨α, by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hα).symm⟩
  have hE_so : IsHermitianSelfOrthogonal 2 hq4 E := by
    rw [isHermitianSelfOrthogonal_iff]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hinner_app : hermitianInner 2 (f x) (f y) =
        hermitianInner 2 (x : Fin n → GaloisField 2 2) y +
          ∑ j : Fin m, (hermitianInner 2 (e j) x) ^ 2 * hermitianInner 2 (e j) y := by
      rw [hermitianInner_def, hermitianInner_def, ← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type, f, appendLinearMap, innerMap]
    have hxCW : (x : Fin n → GaloisField 2 2) ∈ Cd ⊔ W := by rw [hCW_eq]; exact x.2
    have hyCW : (y : Fin n → GaloisField 2 2) ∈ Cd ⊔ W := by rw [hCW_eq]; exact y.2
    obtain ⟨u₁, hu₁Cd, w₁, hw₁W, hxw₁⟩ := Submodule.mem_sup.mp hxCW
    obtain ⟨u₂, hu₂Cd, w₂, hw₂W, hyw₂⟩ := Submodule.mem_sup.mp hyCW
    obtain ⟨α, rfl⟩ := hW_span w₁ hw₁W; obtain ⟨β, rfl⟩ := hW_span w₂ hw₂W
    have hcoeff : ∀ {z u : Fin n → GaloisField 2 2} {γ : Fin m → GaloisField 2 2},
        u ∈ Cd → u + ∑ k : Fin m, γ k • e k = z → ∀ j, hermitianInner 2 (e j) z = γ j :=
      fun hu hz j ↦ by
        rw [← hz, hermitianInner_add_right,
          (mem_hermitianDual' hq4).mp hu (e j) (hW_le_C (heW j)), zero_add, h_ortho_eval]
    have hxy_inner : hermitianInner 2 (x : Fin n → GaloisField 2 2) y =
        ∑ j : Fin m, α j ^ 2 * β j := by
      rw [← hxw₁, hermitianInner_add_left hq4, (mem_hermitianDual hq4).mp hu₁Cd _ y.2,
        zero_add, ← hyw₂, hermitianInner_add_right,
        (mem_hermitianDual' hq4).mp hu₂Cd _ (hW_le_C hw₁W), zero_add, hermitianInner_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hermitianInner_smul_left, h_ortho_eval j β]
    rw [hinner_app, hxy_inner]
    simp_rw [hcoeff hu₁Cd hxw₁, hcoeff hu₂Cd hyw₂]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ gf4_add_self _
  have hE_sd : IsHermitianSelfDual 2 hq4 E := by
    apply hE_so.isHermitianSelfDual_of_card_le_two_mul_finrank
    have hdim_sum := finrank_add_finrank_hermitianDual hq4 C
    have hCd_dim' : Module.finrank (GaloisField 2 2) Cd ≤ Module.finrank (GaloisField 2 2) C :=
      Submodule.finrank_mono hle
    change Module.finrank (GaloisField 2 2) C + Module.finrank (GaloisField 2 2) Cd =
      Fintype.card (Fin n) at hdim_sum
    rw [Fintype.card_fin] at hdim_sum ⊢; rw [hE_dim]
    change n + (Module.finrank (GaloisField 2 2) C - Module.finrank (GaloisField 2 2) Cd) ≤ _
    omega
  have hd_ge : (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≤
      (E : Set (Fin (n + m) → GaloisField 2 2)).hammingMinDist := by
    by_cases hC_bot : C = ⊥
    · simp [hC_bot]
    · refine (Set.le_hammingMinDist_iff_hammingNorm fun h ↦
        range_ne_bot_of_inj hC_bot hf_inj (Submodule.toAddSubgroup_injective h)).mpr ?_
      rintro _ ⟨x, rfl⟩ hx0
      have hx_ne : (x : Fin n → GaloisField 2 2) ≠ 0 := fun h ↦ hx0 <| by
        have hx_sub : x = 0 := Subtype.ext h; subst hx_sub; exact map_zero f
      have hw_ge : hammingNorm (x : Fin n → GaloisField 2 2) ≤ hammingNorm (f x) := by
        change _ ≤ hammingNorm (Fin.append (x : Fin n → GaloisField 2 2) (innerMap x))
        rw [hammingNorm_append]; exact Nat.le_add_right _ _
      exact (Set.hammingMinDist_le_hammingNorm C.zero_mem x.2 hx_ne).trans hw_ge
  refine ⟨E, hE_sd, hE_dim, hd_ge, fun hodd ↦ ?_⟩
  by_cases hE_bot : E = ⊥
  · have hC_bot : C = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← hE_dim, hE_bot, finrank_bot])
    have hc0 : (C : Set (Fin n → GaloisField 2 2)).hammingMinDist = 0 := by simp [hC_bot]
    exact absurd (hc0 ▸ hodd) (by decide)
  · obtain ⟨w, hwE, _, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      fun h ↦ hE_bot (Submodule.toAddSubgroup_injective h)
    have hself0 := (isHermitianSelfOrthogonal_iff hq4).mp
      hE_sd.isHermitianSelfOrthogonal w hwE w hwE
    have hsum : hermitianInner 2 w w = (hammingNorm w : GaloisField 2 2) := by
      let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
      rw [hermitianInner_def, hammingNorm, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · have h3 := FiniteField.pow_card_sub_one_eq_one (w i) hwi
        rw [show Fintype.card (GaloisField 2 2) = 4 by
          simpa only [Nat.card_eq_fintype_card] using gf4_card] at h3
        simpa [hwi, pow_succ] using h3
    have hdvd2 : 2 ∣ hammingNorm w :=
      (CharP.cast_eq_zero_iff (GaloisField 2 2) 2 (hammingNorm w)).mp (hsum ▸ hself0)
    have heven : Even (E : Set (Fin (n + m) → GaloisField 2 2)).hammingMinDist :=
      hw_wt ▸ even_iff_two_dvd.mpr hdvd2
    have hne : (C : Set (Fin n → GaloisField 2 2)).hammingMinDist ≠
        (E : Set (Fin (n + m) → GaloisField 2 2)).hammingMinDist := fun heq ↦
      Nat.not_odd_iff_even.mpr heven (heq ▸ hodd)
    omega

end QuantumAndSelfDualBridge

end Papers.arxiv_2403_04600
