module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basic

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Order.Sym2
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# Upper-Triangular Trace Formulas for Symmetric and Exterior Squares (Section 5)

Helper trace lemmas for Section 5 of Shubhanshi Gupta, *"On the restriction of some irreducible
mod $p$ representations"* (`arXiv:2405.20007`, L537), computing the trace of an upper-triangular
endomorphism on `Sym[k]^2 M` and `⋀[k]^2 M` in arbitrary characteristic:

* `trace_symSquare_upperTriangular`:
  $\mathrm{Tr}(\mathrm{Sym}^2(f)) = \sum_{i \le j} \lambda_i \lambda_j$.
* `trace_altSquare_upperTriangular`:
  $\mathrm{Tr}(\mathrm{Alt}^2(f)) = \sum_{i < j} \lambda_i \lambda_j$.
-/

public section

namespace Papers.arxiv_2405_20007

open scoped TensorProduct

section UpperTriangularSquareTraces

private theorem tprod_finTwo_add_right {k : Type} {M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (u v₁ v₂ : M) :
    (⨂ₛ[k] t : Fin 2, ![u, v₁ + v₂] t) =
      (⨂ₛ[k] t : Fin 2, ![u, v₁] t) + (⨂ₛ[k] t : Fin 2, ![u, v₂] t) := by
  have h1 : ![u, v₁ + v₂] = Function.update ![u, 0] 1 (v₁ + v₂) := by ext t; fin_cases t <;> rfl
  have h2 : ![u, v₁] = Function.update ![u, 0] 1 v₁ := by ext t; fin_cases t <;> rfl
  have h3 : ![u, v₂] = Function.update ![u, 0] 1 v₂ := by ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]

private theorem tprod_finTwo_smul_right {k : Type} {M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (u : M) (a : k) (v : M) :
    (⨂ₛ[k] t : Fin 2, ![u, a • v] t) = a • (⨂ₛ[k] t : Fin 2, ![u, v] t) := by
  have h1 : ![u, a • v] = Function.update ![u, 0] 1 (a • v) := by ext t; fin_cases t <;> rfl
  have h2 : ![u, v] = Function.update ![u, 0] 1 v := by ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_smul, ← h2]
  rfl

private theorem tprod_finTwo_add_left {k : Type} {M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (u₁ u₂ v : M) :
    (⨂ₛ[k] t : Fin 2, ![u₁ + u₂, v] t) =
      (⨂ₛ[k] t : Fin 2, ![u₁, v] t) + (⨂ₛ[k] t : Fin 2, ![u₂, v] t) := by
  have h1 : ![u₁ + u₂, v] = Function.update ![0, v] 0 (u₁ + u₂) := by ext t; fin_cases t <;> rfl
  have h2 : ![u₁, v] = Function.update ![0, v] 0 u₁ := by ext t; fin_cases t <;> rfl
  have h3 : ![u₂, v] = Function.update ![0, v] 0 u₂ := by ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]

private theorem tprod_finTwo_smul_left {k : Type} {M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (a : k) (u v : M) :
    (⨂ₛ[k] t : Fin 2, ![a • u, v] t) = a • (⨂ₛ[k] t : Fin 2, ![u, v] t) := by
  have h1 : ![a • u, v] = Function.update ![0, v] 0 (a • u) := by ext t; fin_cases t <;> rfl
  have h2 : ![u, v] = Function.update ![0, v] 0 u := by ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_smul, ← h2]
  rfl

private theorem tprod_finTwo_sum_right {k : Type} {ι M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (u : M) (s : Finset ι) (g : ι → M) :
    (⨂ₛ[k] t : Fin 2, ![u, ∑ j ∈ s, g j] t) = ∑ j ∈ s, (⨂ₛ[k] t : Fin 2, ![u, g j] t) := by
  have h1 : ![u, ∑ j ∈ s, g j] = Function.update ![u, 0] 1 (∑ j ∈ s, g j) := by
    ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ext t; fin_cases t <;> rfl

private theorem tprod_finTwo_sum_left {k : Type} {ι M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (s : Finset ι) (g : ι → M) (v : M) :
    (⨂ₛ[k] t : Fin 2, ![∑ i ∈ s, g i, v] t) = ∑ i ∈ s, (⨂ₛ[k] t : Fin 2, ![g i, v] t) := by
  have h1 : ![∑ i ∈ s, g i, v] = Function.update ![0, v] 0 (∑ i ∈ s, g i) := by
    ext t; fin_cases t <;> rfl
  rw [h1, MultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ext t; fin_cases t <;> rfl

/-- Trace of the symmetric square $\mathrm{Sym}^2(f)$ of an upper-triangular linear map $f$
in arbitrary characteristic: $\mathrm{Tr}(\mathrm{Sym}^2(f)) = \sum_{i \le j} \lambda_i \lambda_j$.
-/
theorem trace_symSquare_upperTriangular {k ι : Type} [Field k] [Fintype ι] [LinearOrder ι]
    {M : Type*} [AddCommGroup M] [Module k M] (b : Module.Basis ι k M) (f : M →ₗ[k] M)
    (eig : ι → k)
    (hf : ∀ j : ι, ∃ c : ι → k,
      f (b j) = eig j • b j + ∑ i ∈ Finset.univ.filter (· < j), c i • b i) :
    LinearMap.trace k (Sym[k]^2 M) (SymmetricPower.map f) =
      ∑ p : {p : ι × ι // p.1 ≤ p.2}, eig p.1.1 * eig p.1.2 := by
  classical
  let P := {p : ι × ι // p.1 ≤ p.2}
  let φ : P ≃ Sym ι 2 := Sym2.sortEquiv.symm.trans (Sym2.equivSym ι)
  let B : Module.Basis P k (Sym[k]^2 M) := (b.symmetricPower 2).reindex φ.symm
  rw [LinearMap.trace_eq_matrix_trace k B, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hφ_coe (p' : P) : (φ p' : Multiset ι) = p'.1.1 ::ₘ p'.1.2 ::ₘ 0 := by rfl
  have hφ_ofFn (p' : P) : φ p' = Sym.ofFn ![p'.1.1, p'.1.2] := by
    apply Sym.coe_injective
    calc (φ p' : Multiset ι) = p'.1.1 ::ₘ p'.1.2 ::ₘ 0 := hφ_coe p'
      _ = ([p'.1.1, p'.1.2] : List ι) := rfl
      _ = (Sym.ofFn ![p'.1.1, p'.1.2] : Multiset ι) := by
        simp [Sym.coe_ofFn, List.ofFn_succ, List.ofFn_zero]
  have hBp : B p = ⨂ₛ[k] t : Fin 2, ![b p.1.1, b p.1.2] t := by
    change ((b.symmetricPower 2).reindex φ.symm) p = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.symmetricPower_apply,
      hφ_ofFn p, SymmetricPower.tprodOfSym_ofFn]
    congr 1; ext t; fin_cases t <;> rfl
  have hkill (x y : ι) (hx : x < p.1.1 ∨ (x = p.1.1 ∧ y < p.1.2)) (hy : y ≤ p.1.2) :
      (b.symmetricPower 2).repr (⨂ₛ[k] t : Fin 2, ![b x, b y] t) (φ p) = 0 := by
    have hts : (⨂ₛ[k] t : Fin 2, ![b x, b y] t) = b.symmetricPower 2 (Sym.ofFn ![x, y]) := by
      rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
      congr 1; ext t; fin_cases t <;> rfl
    rw [hts, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro heq
    have hmset : (Sym.ofFn ![x, y] : Multiset ι) = (φ p : Multiset ι) :=
      congrArg Sym.toMultiset heq.symm
    have hcnt (z : ι) : Multiset.count z ([x, y] : Multiset ι) =
        Multiset.count z (p.1.1 ::ₘ p.1.2 ::ₘ 0) := by
      simpa [hφ_coe p, Sym.coe_ofFn] using congrArg (Multiset.count z) hmset
    have hmem : ∀ z : ι, z = x ∨ z = y ↔ z = p.1.1 ∨ z = p.1.2 := fun z ↦ by
      have := congrArg (0 < ·) (hcnt z)
      simpa [Multiset.count_pos] using this
    rcases hx with hxp | ⟨hxp, hyp⟩
    · rcases (hmem x).mp (Or.inl rfl) with h1 | h2
      · subst h1; exact absurd hxp (lt_irrefl _)
      · rcases (hmem p.1.1).mpr (Or.inl rfl) with h | h
        · exact hxp.ne' h
        · exact absurd (calc p.1.2 = x := h2.symm
            _ < p.1.1 := hxp
            _ ≤ p.1.2 := p.2) (lt_irrefl _)
    · have h1 := hcnt p.1.2
      rw [hxp] at h1
      by_cases h12 : p.1.1 = p.1.2 <;> simp [h12, hyp.ne] at h1
  obtain ⟨c₁, hc₁⟩ := hf p.1.1
  obtain ⟨c₂, hc₂⟩ := hf p.1.2
  have hrepr (x y : ι) : B.repr (⨂ₛ[k] t : Fin 2, ![b x, b y] t) p =
      (b.symmetricPower 2).repr (⨂ₛ[k] t : Fin 2, ![b x, b y] t) (φ p) := by
    simp [B, Module.Basis.repr_reindex]
  have hmap : SymmetricPower.map f (B p) = ⨂ₛ[k] t : Fin 2, ![f (b p.1.1), f (b p.1.2)] t := by
    rw [hBp, SymmetricPower.map_tprod]; congr 1; ext t; fin_cases t <;> rfl
  rw [hmap, hc₁, tprod_finTwo_add_left, tprod_finTwo_smul_left, tprod_finTwo_sum_left,
    map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  have hz1 : ∑ i ∈ Finset.univ.filter (· < p.1.1),
      (B.repr (⨂ₛ[k] t : Fin 2, ![c₁ i • b i, f (b p.1.2)] t)) p = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hip : i < p.1.1 := (Finset.mem_filter.mp hi).2
      rw [tprod_finTwo_smul_left, hc₂, tprod_finTwo_add_right, tprod_finTwo_smul_right,
        tprod_finTwo_sum_right, map_smul, Finsupp.smul_apply, map_add, Finsupp.add_apply,
        map_smul, Finsupp.smul_apply, map_sum, Finsupp.finsetSum_apply, hrepr,
        hkill i p.1.2 (Or.inl hip) le_rfl, smul_zero, zero_add]
      have hsub : ∑ j ∈ Finset.univ.filter (· < p.1.2),
          (B.repr (⨂ₛ[k] t : Fin 2, ![b i, c₂ j • b j] t)) p = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [tprod_finTwo_smul_right, map_smul, Finsupp.smul_apply, hrepr,
            hkill i j (Or.inl hip) (Finset.mem_filter.mp hj).2.le, smul_zero]
      rw [hsub, smul_zero]
  rw [hz1, add_zero, hc₂, tprod_finTwo_add_right, tprod_finTwo_smul_right, tprod_finTwo_sum_right,
    map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    ← hBp, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
  have hz2 : ∑ j ∈ Finset.univ.filter (· < p.1.2),
      (B.repr (⨂ₛ[k] t : Fin 2, ![b p.1.1, c₂ j • b j] t)) p = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [tprod_finTwo_smul_right, map_smul, Finsupp.smul_apply, hrepr,
        hkill p.1.1 j (Or.inr ⟨rfl, (Finset.mem_filter.mp hj).2⟩) (Finset.mem_filter.mp hj).2.le,
        smul_zero]
  rw [hz2, add_zero]

/-- Trace of the exterior square $\mathrm{Alt}^2(f)$ of an upper-triangular linear map $f$
in arbitrary characteristic: $\mathrm{Tr}(\mathrm{Alt}^2(f)) = \sum_{i < j} \lambda_i \lambda_j$.
-/
theorem trace_altSquare_upperTriangular {k ι : Type} [Field k] [Fintype ι] [LinearOrder ι]
    {M : Type*} [AddCommGroup M] [Module k M] (b : Module.Basis ι k M) (f : M →ₗ[k] M)
    (eig : ι → k)
    (hf : ∀ j : ι, ∃ c : ι → k,
      f (b j) = eig j • b j + ∑ i ∈ Finset.univ.filter (· < j), c i • b i) :
    LinearMap.trace k (⋀[k]^2 M) (_root_.exteriorPower.map 2 f) =
      ∑ p : {p : ι × ι // p.1 < p.2}, eig p.1.1 * eig p.1.2 := by
  classical
  let P := {p : ι × ι // p.1 < p.2}
  let φ : P ≃ Set.powersetCard ι 2 :=
    { toFun := fun p ↦ ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
      invFun := fun s ↦
        let e := Set.powersetCard.ofFinEmbEquiv.symm s
        ⟨(e 0, e 1), e.strictMono (by decide)⟩
      left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext <| by
        dsimp only
        let s : Set.powersetCard ι 2 := ⟨{x, y}, Finset.card_pair hxy.ne⟩
        let e := Set.powersetCard.ofFinEmbEquiv.symm s
        have he0 : e 0 ∈ ({x, y} : Finset ι) :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (e 0)).mp ⟨0, rfl⟩
        have he1 : e 1 ∈ ({x, y} : Finset ι) :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (e 1)).mp ⟨1, rfl⟩
        have hlt : e 0 < e 1 := e.strictMono (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he0 he1
        rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1
        · exact absurd (h0.trans h1.symm) hlt.ne
        · exact Prod.ext h0 h1
        · exact absurd (h1 ▸ h0 ▸ hlt) (not_lt_of_gt hxy)
        · exact absurd (h0.trans h1.symm) hlt.ne
      right_inv := fun s ↦ Subtype.ext <| Finset.ext fun z ↦ by
        let e := Set.powersetCard.ofFinEmbEquiv.symm s
        have hm : z ∈ s ↔ z ∈ Set.range e :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s z).symm
        change (z ∈ ({e 0, e 1} : Finset ι)) ↔ z ∈ s
        rw [hm, Set.mem_range, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩ }
  let B : Module.Basis P k (⋀[k]^2 M) := (b.exteriorPower 2).reindex φ.symm
  rw [LinearMap.trace_eq_matrix_trace k B, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B.repr (_root_.exteriorPower.map 2 f (B p)) p =
      LinearMap.toMatrix (b.exteriorPower 2) (b.exteriorPower 2)
        (_root_.exteriorPower.map 2 f) (φ p) (φ p) := by
    simp [B, LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex]
  rw [hB, Module.Basis.toMatrix_exteriorPower_map]
  let e := Set.powersetCard.ofFinEmbEquiv.symm (φ p)
  have he0 : e 0 = p.1.1 := by
    simpa [e, φ] using congrArg Prod.fst (congrArg Subtype.val (φ.left_inv p))
  have he1 : e 1 = p.1.2 := by
    simpa [e, φ] using congrArg Prod.snd (congrArg Subtype.val (φ.left_inv p))
  have htri (i j : ι) (hij : i < j) : LinearMap.toMatrix b b f j i = 0 := by
    obtain ⟨c, hc⟩ := hf i
    rw [LinearMap.toMatrix_apply, hc, map_add, map_smul, map_sum, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hij.ne', smul_zero, zero_add]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne ((Finset.mem_filter.mp hr).2.trans hij).ne', smul_zero]
  have hdiag_f (i : ι) : LinearMap.toMatrix b b f i i = eig i := by
    obtain ⟨c, hc⟩ := hf i
    rw [LinearMap.toMatrix_apply, hc, map_add, map_smul, map_sum, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    have hz : ∑ r ∈ Finset.univ.filter (· < i), (b.repr (c r • b r)) i = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Finset.mem_filter.mp hr).2.ne', smul_zero]
    rw [hz, add_zero]
  rw [Matrix.det_fin_two]
  change LinearMap.toMatrix b b f (e 0) (e 0) * LinearMap.toMatrix b b f (e 1) (e 1) -
      LinearMap.toMatrix b b f (e 1) (e 0) * LinearMap.toMatrix b b f (e 0) (e 1) =
    eig p.1.1 * eig p.1.2
  rw [he0, he1, hdiag_f p.1.1, hdiag_f p.1.2, htri p.1.1 p.1.2 p.2, zero_mul, sub_zero]

end UpperTriangularSquareTraces

end Papers.arxiv_2405_20007

end
