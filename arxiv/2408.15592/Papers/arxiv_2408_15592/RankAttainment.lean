module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15592.RankSupport

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rank-Support Attainment (Berhuy–Fasel–Garotta)

This module proves the Berhuy–Fasel–Garotta codeword-attainment theorem for rank-metric codes over
an arbitrary (possibly infinite) field extension $\mathbb{E}/\mathbb{F}$: whenever the code length
satisfies $n \le [\mathbb{E} : \mathbb{F}]$, every $\mathbb{E}$-linear code
$C \le_{\mathbb{E}} \mathbb{E}^n$ contains a codeword $\alpha \in C$ whose rank support equals
the rank support of the entire code, $\mathrm{rsupp}(\alpha) = \chi(C)$
(`RankMetric.exists_word_rowSupport_eq_rankSupport`).

* **Finite base field**: hyperplane-union cardinality bound comparing the $q$-binomial count of
  $1$-dimensional subspaces of a complement $V$ of $\chi(C)^\bot$ with
  $|\mathbb{E}| = q^{[\mathbb{E}:\mathbb{F}]}$.
* **Infinite base field**: algebraic-geometry / polynomial-determinant argument showing that a
  codeword $\alpha \in C$ maximizing $\dim_{\mathbb{F}} \mathrm{rsupp}(\alpha)$ satisfies
  $\mathrm{rsupp}(\alpha) = \chi(C)$.

## Main declarations

* `RankMetric.exists_word_rowSupport_eq_rankSupport`: if `n ≤ Module.finrank F E`, every
  `E`-subcode `C : Submodule E (Fin n → E)` contains a codeword `α ∈ C` with
  `_root_.RankMetric.rowSupport F E α = rankSupport F (C : Set (Fin n → E))`.

## Source correspondence

* `main.tex`:
  * Section 2.1 (lines 217–225): Lemma 2.2 (citing Berhuy–Fasel–Garotta [10, Theorem 3.1]).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15592

namespace RankMetric

section BerhuyFaselGarotta

private lemma exists_not_mem_hyp_biUnion {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite F] {n : ℕ}
    {V : Submodule F (Fin n → F)} {d : ℕ} (hVdim : Module.finrank F V = d)
    (hdm : d ≤ Module.finrank F E) {C : Submodule E (Fin n → E)}
    (hkpos : 1 ≤ Module.finrank E C)
    (hyp : {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} → Submodule E C)
    (hhyp_dim : ∀ L, Module.finrank E (hyp L) = Module.finrank E C - 1) :
    ∃ α : C, ∀ L, α ∉ hyp L := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hEcard : Fintype.card E = q ^ Module.finrank F E := Module.card_eq_pow_finrank
  have hcardC : Fintype.card C = q ^ (Module.finrank F E * Module.finrank E C) := by
    have h1 : Fintype.card C = Fintype.card E ^ Module.finrank E C := Module.card_eq_pow_finrank
    rw [h1, hEcard, ← pow_mul]
  have hcard_hyp : ∀ L, Fintype.card (hyp L) =
      q ^ (Module.finrank F E * (Module.finrank E C - 1)) := fun L ↦ by
    have h1 : Fintype.card (hyp L) = Fintype.card E ^ Module.finrank E (hyp L) := by
      convert Module.card_eq_pow_finrank (K := E) (V := hyp L)
    rw [h1, hEcard, hhyp_dim L, ← pow_mul]
  have hLcount :
      Fintype.card {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} <
        q ^ Module.finrank F E := by
    have hnc : Fintype.card {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} =
        qBinom q d 1 := by
      have h := Submodule.natCard_le_and_finrank_eq V 1
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hVdim] at h
    rw [hnc]
    have hmul : qBinom q d 1 * (q - 1) = q ^ d - 1 := qBinom_one_right_mul_sub_one q d
    have hqd : q ^ d ≤ q ^ Module.finrank F E := Nat.pow_le_pow_right (by omega) hdm
    have hlt : q ^ d - 1 < q ^ Module.finrank F E * (q - 1) := by
      have h1 : q ^ d - 1 < q ^ d := Nat.sub_lt (Nat.pow_pos (by omega)) zero_lt_one
      have h2 : q ^ d ≤ q ^ Module.finrank F E * (q - 1) :=
        Nat.le_mul_of_pos_right _ (by omega) |>.trans' hqd
      omega
    rw [← hmul] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  let bad : Finset C :=
    Finset.univ.biUnion fun L ↦ Finset.univ.map (Function.Embedding.subtype (· ∈ hyp L))
  have hbad_card : bad.card < Fintype.card C := by
    have hle_sum : bad.card ≤
        ∑ L : {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1},
          Fintype.card (hyp L) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine Finset.sum_le_sum fun L _ ↦ ?_
      rw [Finset.card_map, Finset.card_univ]
    have hsum_eq :
        (∑ L : {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1},
          Fintype.card (hyp L)) =
          Fintype.card {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} *
            q ^ (Module.finrank F E * (Module.finrank E C - 1)) := by
      simp_rw [hcard_hyp, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul_lt :
        Fintype.card {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} *
            q ^ (Module.finrank F E * (Module.finrank E C - 1)) <
          q ^ Module.finrank F E * q ^ (Module.finrank F E * (Module.finrank E C - 1)) :=
      Nat.mul_lt_mul_of_pos_right hLcount (Nat.pow_pos (by omega))
    have hpow_eq :
        q ^ Module.finrank F E * q ^ (Module.finrank F E * (Module.finrank E C - 1)) =
          q ^ (Module.finrank F E * Module.finrank E C) := by
      rw [← pow_add]
      congr 1
      have h1 : Module.finrank E C = 1 + (Module.finrank E C - 1) := by omega
      nth_rw 2 [h1]
      ring
    exact hle_sum.trans_lt (hsum_eq ▸ hmul_lt.trans_eq (hpow_eq.trans hcardC.symm))
  have hex_good : ∃ α : C, α ∉ bad := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ bad := fun α _ ↦ hall α
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨α, hαnot⟩ := hex_good
  refine ⟨α, fun L hmem ↦ hαnot ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨L, Finset.mem_univ _, Finset.mem_map.mpr ⟨⟨α, hmem⟩, Finset.mem_univ _, rfl⟩⟩

private lemma exists_word_rowSupport_eq_rankSupport_finite {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Finite F] {n : ℕ} (hn : n ≤ Module.finrank F E)
    (C : Submodule E (Fin n → E)) :
    ∃ α ∈ C, _root_.RankMetric.rowSupport F E α = rankSupport F (C : Set (Fin n → E)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  set U := rankSupport F (C : Set (Fin n → E))
  set d := Module.finrank F U
  by_cases hC0 : C = ⊥
  · refine ⟨0, C.zero_mem, ?_⟩
    simp [U, hC0, rowSupport_zero]
  · have hkpos : 1 ≤ Module.finrank E C :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hC0 (Submodule.finrank_eq_zero.mp h))
    have hdm : d ≤ Module.finrank F E :=
      (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun F) |>.trans hn
    obtain ⟨V, hVU⟩ := Submodule.exists_isCompl U.euclideanDual
    have hVdim : Module.finrank F V = d := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V U.euclideanDual
      rw [hVU.symm.sup_eq_top, hVU.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun F] at hgrass
      have hdual := Submodule.finrank_add_finrank_euclideanDual U
      rw [Fintype.card_fin] at hdual
      omega
    let hyp (L : {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1}) :
        Submodule E C :=
      let ℓ := Classical.choose (finrank_eq_one_iff'.mp L.2.2)
      LinearMap.ker
        ({ toFun := fun α ↦ (α.1 ⬝ᵥ embedWord F E n ℓ.1)
           map_add' := fun α₁ α₂ ↦ add_dotProduct _ _ _
           map_smul' := fun c α ↦ by rw [SetLike.val_smul, smul_dotProduct]; rfl } : C →ₗ[E] E)
    have hhyp_dim : ∀ L, Module.finrank E (hyp L) = Module.finrank E C - 1 := fun L ↦ by
      let ℓ := Classical.choose (finrank_eq_one_iff'.mp L.2.2)
      have hℓ_spec := Classical.choose_spec (finrank_eq_one_iff'.mp L.2.2)
      have hℓ_ne : (ℓ : Fin n → F) ≠ 0 := fun hz ↦ hℓ_spec.1 (Subtype.ext hz)
      have hℓ_not_dual : (ℓ : Fin n → F) ∉ U.euclideanDual := by
        intro hmem
        have hbot : (ℓ : Fin n → F) ∈ V ⊓ U.euclideanDual := ⟨L.2.1 ℓ.2, hmem⟩
        rw [hVU.symm.inf_eq_bot, Submodule.mem_bot] at hbot
        exact hℓ_ne hbot
      rw [← comap_embedWord_euclideanDual] at hℓ_not_dual
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem,
        Submodule.mem_euclideanDual] at hℓ_not_dual
      push Not at hℓ_not_dual
      obtain ⟨α₀, hα₀C, hα₀dot⟩ := hℓ_not_dual
      let fL : C →ₗ[E] E :=
        { toFun := fun α ↦ (α.1 ⬝ᵥ embedWord F E n ℓ.1)
          map_add' := fun α₁ α₂ ↦ add_dotProduct _ _ _
          map_smul' := fun c α ↦ by rw [SetLike.val_smul, smul_dotProduct]; rfl }
      have hfL_surj : Function.Surjective fL := by
        intro y
        refine ⟨(y * (α₀ ⬝ᵥ embedWord F E n ℓ.1)⁻¹) • ⟨α₀, hα₀C⟩, ?_⟩
        change ((y * (α₀ ⬝ᵥ embedWord F E n ℓ.1)⁻¹) • α₀) ⬝ᵥ embedWord F E n ℓ.1 = y
        rw [smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hα₀dot, mul_one]
      have hrn := fL.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hfL_surj, finrank_top, Module.finrank_self E] at hrn
      change 1 + Module.finrank E (hyp L) = Module.finrank E C at hrn
      omega
    obtain ⟨α, hαnot⟩ := exists_not_mem_hyp_biUnion hVdim hdm hkpos hyp hhyp_dim
    refine ⟨α.1, α.2, le_antisymm (rowSupport_le_rankSupport α.2) ?_⟩
    by_contra hnotle
    have hlt_supp : _root_.RankMetric.rowSupport F E α.1 < U :=
      lt_of_le_of_ne (rowSupport_le_rankSupport α.2) fun heq ↦ hnotle heq.ge
    have hinf_ne : V ⊓ (_root_.RankMetric.rowSupport F E α.1).euclideanDual ≠ ⊥ := by
      intro hbot
      have hgrass :=
        Submodule.finrank_sup_add_finrank_inf_eq V
          (_root_.RankMetric.rowSupport F E α.1).euclideanDual
      rw [hbot, finrank_bot, add_zero, hVdim] at hgrass
      have hdual1 :=
        Submodule.finrank_add_finrank_euclideanDual (_root_.RankMetric.rowSupport F E α.1)
      have hdual2 := Submodule.finrank_add_finrank_euclideanDual U
      have hfin_lt : Module.finrank F (_root_.RankMetric.rowSupport F E α.1) <
          Module.finrank F U :=
        Submodule.finrank_strictMono hlt_supp
      have hle_sup :=
        Submodule.finrank_le (V ⊔ (_root_.RankMetric.rowSupport F E α.1).euclideanDual)
      rw [Module.finrank_fin_fun F] at hle_sup
      rw [Fintype.card_fin] at hdual1 hdual2
      have hU_dim : d = Module.finrank F U := rfl
      omega
    rw [ne_eq, eq_bot_iff] at hinf_ne
    obtain ⟨v, ⟨hvV, hv_dual⟩, hv0⟩ := IsConcreteLE.not_le_iff_exists.mp hinf_ne
    let L₀ : {L : Submodule F (Fin n → F) // L ≤ V ∧ Module.finrank F L = 1} :=
      ⟨Submodule.span F {v}, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV),
        finrank_span_singleton hv0⟩
    apply hαnot L₀
    let ℓ := Classical.choose (finrank_eq_one_iff'.mp L₀.2.2)
    have hℓ_mem : (ℓ : Fin n → F) ∈ Submodule.span F {v} := ℓ.2
    rw [Submodule.mem_span_singleton] at hℓ_mem
    obtain ⟨c, hc⟩ := hℓ_mem
    have hℓ_dual : (ℓ : Fin n → F) ∈ (_root_.RankMetric.rowSupport F E α.1).euclideanDual := by
      rw [← hc]
      exact Submodule.smul_mem _ c hv_dual
    rw [← rankSupport_singleton, ← comap_embedWord_euclideanDualSet, Submodule.mem_comap,
      Submodule.restrictScalars_mem, mem_euclideanDualSet] at hℓ_dual
    exact hℓ_dual α.1 rfl

private lemma exists_fin_basis_of_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Finite ι] (v : ι → V) :
    ∃ (r : ℕ) (s : Fin r → ι),
      LinearIndependent F (v ∘ s) ∧
        Submodule.span F (Set.range (v ∘ s)) = Submodule.span F (Set.range v) := by
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' F v
  have : Finite κ := Finite.of_injective a ha_inj
  cases nonempty_fintype κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨Fintype.card κ, a ∘ e.symm, ?_, ?_⟩
  · have heq : v ∘ (a ∘ e.symm) = (v ∘ a) ∘ e.symm := rfl
    rw [heq]
    exact ha_li.comp e.symm e.symm.injective
  · have hrange : Set.range (v ∘ (a ∘ e.symm)) = Set.range (v ∘ a) := by
      ext x
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e k, by simp [hk]⟩⟩
    rw [hrange, ha_span]

private lemma finrank_span_range_eq_finrank_rowSupport {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (γ : Fin n → E) :
    Module.finrank F (Submodule.span F (Set.range γ)) =
      Module.finrank F (_root_.RankMetric.rowSupport F E γ) := by
  let ψ : (Fin n → F) →ₗ[F] E :=
    { toFun := fun u ↦ γ ⬝ᵥ embedWord F E n u
      map_add' := fun u₁ u₂ ↦ by simp [dotProduct_add]
      map_smul' := fun c u ↦ by simp [dotProduct_smul] }
  have hker : LinearMap.ker ψ = (_root_.RankMetric.rowSupport F E γ).euclideanDual := by
    ext u
    rw [LinearMap.mem_ker, ← rankSupport_singleton, ← comap_embedWord_euclideanDualSet,
      Submodule.mem_comap, Submodule.restrictScalars_mem, mem_euclideanDualSet]
    simp [ψ]
  have hrange : LinearMap.range ψ = Submodule.span F (Set.range γ) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨u, rfl⟩
      change γ ⬝ᵥ embedWord F E n u ∈ _
      rw [dotProduct_embedWord_eq_sum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j (1 : F), ?_⟩
      change γ ⬝ᵥ embedWord F E n (Pi.single j 1) = γ j
      rw [dotProduct_embedWord_eq_sum]; simp [Pi.single_apply]
  have hrn := ψ.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hker, hrange] at hrn
  have hdual := Submodule.finrank_add_finrank_euclideanDual (_root_.RankMetric.rowSupport F E γ)
  rw [Fintype.card_fin] at hdual
  omega

private lemma det_submatrix_basis_ne_zero {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {m r : ℕ} (τ : Module.Basis (Fin m) F E) {u : Fin (r + 1) → E}
    (hu_li : LinearIndependent F u) :
    ∃ I : Fin (r + 1) → Fin m,
      ((Matrix.of fun i k ↦ τ.repr (u k) i).submatrix I id).det ≠ 0 := by
  let A : Matrix (Fin m) (Fin (r + 1)) F := Matrix.of fun i k ↦ τ.repr (u k) i
  have hA_col : LinearIndependent F A.col := by
    let φ : E →ₗ[F] (Fin m → F) :=
      (Finsupp.linearEquivFunOnFinite F F (Fin m)).toLinearMap.comp τ.repr.toLinearMap
    have hφ_ker : LinearMap.ker φ = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact (Finsupp.linearEquivFunOnFinite F F (Fin m)).injective.comp τ.repr.injective
    have heq : A.col = φ ∘ u := by ext k i; rfl
    rw [heq]
    exact hu_li.map' φ hφ_ker
  have hA_rank : A.rank = r + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA_col, Fintype.card_fin]
  have hA_row_dim : Module.finrank F (Submodule.span F (Set.range A.row)) = r + 1 := by
    rwa [← Matrix.rank_eq_finrank_span_row]
  obtain ⟨m', I, hI_li, hI_span⟩ := exists_fin_basis_of_span (F := F) A.row
  have hm'_eq : m' = r + 1 := by
    have h1 : Module.finrank F (Submodule.span F (Set.range (A.row ∘ I))) = m' :=
      (finrank_span_eq_card hI_li).trans (Fintype.card_fin m')
    rw [hI_span, hA_row_dim] at h1
    exact h1.symm
  subst hm'_eq
  refine ⟨I, ?_⟩
  let A0 : Matrix (Fin (r + 1)) (Fin (r + 1)) F := A.submatrix I id
  have hA0_row : LinearIndependent F A0.row := by
    have heq : A0.row = A.row ∘ I := by ext i k; rfl
    rwa [heq]
  intro hdet0
  rw [← Matrix.det_transpose] at hdet0
  obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_vec : A0.vecMul v = 0 := by rwa [← Matrix.mulVec_transpose]
  have hlin : ∑ i : Fin (r + 1), v i • A0.row i = 0 := by
    ext k
    simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun hv_vec k
  exact hv0 (funext (Fintype.linearIndependent_iff.mp hA0_row v hlin))

private lemma mul_dotProduct_mem_span_of_max_finrank {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Infinite F] {n r : ℕ}
    {C : Submodule E (Fin n → E)} {α β : Fin n → E} (hαC : α ∈ C) (hβC : β ∈ C)
    (hmax : ∀ γ ∈ C, Module.finrank F (_root_.RankMetric.rowSupport F E γ) ≤ r) {ℓ : Fin n → F}
    (hdotα : α ⬝ᵥ embedWord F E n ℓ = 0) {s : Fin r → Fin n}
    (hs_li : LinearIndependent F (α ∘ s)) (e₀ : E) :
    e₀ * (β ⬝ᵥ embedWord F E n ℓ) ∈ Submodule.span F (Set.range (α ∘ s)) := by
  classical
  by_contra hnotmem
  let w : E := e₀ * (β ⬝ᵥ embedWord F E n ℓ)
  let u : Fin (r + 1) → E := Fin.lastCases w (α ∘ s)
  have hu_li : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (∑ j : Fin r, c j.castSucc • (α ∘ s) j) + c (Fin.last r) • w = 0 := by
      simpa [u, Fin.sum_univ_castSucc] using hc
    have hclast : c (Fin.last r) = 0 := by
      by_contra hc0
      apply hnotmem
      have hweq : w = (-(c (Fin.last r))⁻¹) • ∑ j : Fin r, c j.castSucc • (α ∘ s) j := by
        have h1 : c (Fin.last r) • w = -∑ j : Fin r, c j.castSucc • (α ∘ s) j :=
          eq_neg_of_add_eq_zero_right hsum
        rw [← inv_smul_smul₀ hc0 w, h1, smul_neg, neg_smul]
      rw [show e₀ * (β ⬝ᵥ embedWord F E n ℓ) = w from rfl, hweq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    rw [hclast, zero_smul, add_zero] at hsum
    have hhead := Fintype.linearIndependent_iff.mp hs_li (fun j ↦ c j.castSucc) hsum
    induction i using Fin.lastCases with
    | last => exact hclast
    | cast j => exact hhead j
  let τ := Module.finBasis F E
  obtain ⟨I, hA0_det⟩ := det_submatrix_basis_ne_zero τ hu_li
  let A0 : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    (Matrix.of fun i k ↦ τ.repr (u k) i).submatrix I id
  let Mpoly : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) :=
    Matrix.of fun i k ↦
      Fin.lastCases
        (Polynomial.C (τ.repr w (I i)))
        (fun j ↦ Polynomial.C (τ.repr (α (s j)) (I i)) +
          Polynomial.X * Polynomial.C (τ.repr (e₀ * β (s j)) (I i)))
        k
  let Npoly : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) :=
    Matrix.of fun i k ↦
      Fin.lastCases
        (Polynomial.X * Polynomial.C (τ.repr w (I i)))
        (fun j ↦ Polynomial.C (τ.repr (α (s j)) (I i)) +
          Polynomial.X * Polynomial.C (τ.repr (e₀ * β (s j)) (I i)))
        k
  have hN_det_eval : ∀ t : F, (Npoly.det).eval t = 0 := by
    intro t
    let γ : Fin n → E := α + (t • e₀) • β
    have hγC : γ ∈ C := C.add_mem hαC (C.smul_mem _ hβC)
    have hγ_span_dim : Module.finrank F (Submodule.span F (Set.range γ)) ≤ r :=
      (finrank_span_range_eq_finrank_rowSupport γ).trans_le (hmax γ hγC)
    let z : Fin (r + 1) → E := Fin.lastCases (t • w) (fun j ↦ γ (s j))
    have hz_mem : ∀ k, z k ∈ Submodule.span F (Set.range γ) := fun k ↦ by
      induction k using Fin.lastCases with
      | last =>
        have hdotγ : γ ⬝ᵥ embedWord F E n ℓ = t • w := by
          change (α + (t • e₀) • β) ⬝ᵥ embedWord F E n ℓ = t • w
          rw [add_dotProduct, hdotα, zero_add, smul_dotProduct, smul_eq_mul,
            Algebra.smul_def, mul_assoc, Algebra.smul_def]
        dsimp only [z]
        rw [Fin.lastCases_last, ← hdotγ, dotProduct_embedWord_eq_sum]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      | cast j =>
        dsimp only [z]
        rw [Fin.lastCases_castSucc]
        exact Submodule.subset_span ⟨s j, rfl⟩
    have hz_dep : ¬ LinearIndependent F z := by
      intro hli
      have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hz_mem))
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
      exact absurd (hle.trans hγ_span_dim) (Nat.not_succ_le_self r)
    have heval_mat : Npoly.map (Polynomial.evalRingHom t) =
        Matrix.of fun i k ↦ τ.repr (z k) (I i) := by
      ext i k
      induction k using Fin.lastCases with
      | last =>
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Npoly, Matrix.of_apply,
          Fin.lastCases_last, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, z]
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      | cast j =>
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Npoly, Matrix.of_apply,
          Fin.lastCases_castSucc, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, z, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
        congr 1
        rw [smul_mul_assoc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hdet_eval : (Npoly.det).eval t = (Npoly.map (Polynomial.evalRingHom t)).det :=
      RingHom.map_det (Polynomial.evalRingHom t) Npoly
    rw [hdet_eval, heval_mat]
    rw [Fintype.linearIndependent_iff] at hz_dep
    push Not at hz_dep
    obtain ⟨c, hc0, j₀, hj₀⟩ := hz_dep
    have hcol_dep : ¬ LinearIndependent F (Matrix.of fun i k ↦ τ.repr (z k) (I i)).col := by
      intro hli
      have hcol_lin :
          ∑ k : Fin (r + 1), c k • (Matrix.of fun i k ↦ τ.repr (z k) (I i)).col k = 0 := by
        ext i
        have hcomp := congrArg (fun x ↦ τ.repr x (I i)) hc0
        rw [map_sum, map_zero] at hcomp
        simpa [Matrix.col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcomp
      exact hj₀ (Fintype.linearIndependent_iff.mp hli c hcol_lin j₀)
    exact Matrix.det_eq_zero_of_not_linearIndependent_cols hcol_dep
  have hN_det_zero : Npoly.det = 0 := Polynomial.zero_of_eval_zero Npoly.det hN_det_eval
  have hN_eq_M : Npoly.det = Polynomial.X * Mpoly.det := by
    have hcol_eq : Npoly = Mpoly.updateCol (Fin.last r)
        ((Polynomial.X : Polynomial F) • Mpoly.col (Fin.last r)) := by
      ext i k
      induction k using Fin.lastCases with
      | last => simp [Npoly, Mpoly, Matrix.updateCol_self, Function.swap]
      | cast j => simp [Npoly, Mpoly]
    have hself : Mpoly.updateCol (Fin.last r) (Mpoly.col (Fin.last r)) = Mpoly :=
      Matrix.updateCol_eq_self Mpoly (Fin.last r)
    rw [hcol_eq, Matrix.det_updateCol_smul, hself]
  rw [hN_eq_M, mul_eq_zero] at hN_det_zero
  have hM_det_zero : Mpoly.det = 0 := hN_det_zero.resolve_left Polynomial.X_ne_zero
  have hM_eval0 : Mpoly.map (Polynomial.evalRingHom 0) = A0 := by
    ext i k
    induction k using Fin.lastCases with
    | last => simp [Mpoly, A0, u]
    | cast j => simp [Mpoly, A0, u]
  have hA0_det0 : A0.det = 0 := by
    have h1 : (Mpoly.det).eval 0 = A0.det := by
      rw [← hM_eval0]
      exact RingHom.map_det (Polynomial.evalRingHom 0) Mpoly
    rw [hM_det_zero, Polynomial.eval_zero] at h1
    exact h1.symm
  exact hA0_det hA0_det0

private lemma exists_word_rowSupport_eq_rankSupport_infinite {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Infinite F] {n : ℕ} (hn : n ≤ Module.finrank F E)
    (C : Submodule E (Fin n → E)) :
    ∃ α ∈ C, _root_.RankMetric.rowSupport F E α = rankSupport F (C : Set (Fin n → E)) := by
  classical
  let dims : Set ℕ := {k : ℕ | ∃ γ ∈ C, Module.finrank F (_root_.RankMetric.rowSupport F E γ) = k}
  have hne : dims.Nonempty := ⟨0, 0, C.zero_mem, by simp [rowSupport_zero]⟩
  have hbdd : BddAbove dims := ⟨n, fun _ ⟨γ, _, h⟩ ↦ h ▸ finrank_rowSupport_le_length γ⟩
  obtain ⟨α, hαC, hα_max⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ γ ∈ C, Module.finrank F (_root_.RankMetric.rowSupport F E γ) ≤
      Module.finrank F (_root_.RankMetric.rowSupport F E α) := fun γ hγC ↦ by
    rw [hα_max]
    exact le_csSup hbdd ⟨γ, hγC, rfl⟩
  refine ⟨α, hαC, le_antisymm (rowSupport_le_rankSupport hαC) ?_⟩
  by_contra hnotle
  rw [rankSupport_le_iff] at hnotle
  push Not at hnotle
  obtain ⟨β, hβC, hβnot⟩ := hnotle
  have hdual_not :
      ¬ (_root_.RankMetric.rowSupport F E α).euclideanDual ≤
          (_root_.RankMetric.rowSupport F E β).euclideanDual := by
    rwa [Submodule.euclideanDual_le_euclideanDual_iff]
  obtain ⟨ℓ, hℓα, hℓβ⟩ := IsConcreteLE.not_le_iff_exists.mp hdual_not
  rw [← rankSupport_singleton, ← comap_embedWord_euclideanDualSet, Submodule.mem_comap,
    Submodule.restrictScalars_mem, mem_euclideanDualSet] at hℓα hℓβ
  have hdotα : α ⬝ᵥ embedWord F E n ℓ = 0 := hℓα α rfl
  have hβ_dot_ne : β ⬝ᵥ embedWord F E n ℓ ≠ 0 := fun h0 ↦ hℓβ fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ h0
  have hlt_U : _root_.RankMetric.rowSupport F E α < rankSupport F (C : Set (Fin n → E)) :=
    lt_of_le_of_ne (rowSupport_le_rankSupport hαC) fun heq ↦
      hβnot ((rowSupport_le_rankSupport hβC).trans_eq heq.symm)
  set r := Module.finrank F (_root_.RankMetric.rowSupport F E α)
  have hrm : r < Module.finrank F E :=
    (Submodule.finrank_strictMono hlt_U).trans_le ((rankWeight_le_length _).trans hn)
  have hspan_dim : Module.finrank F (Submodule.span F (Set.range α)) = r :=
    finrank_span_range_eq_finrank_rowSupport α
  obtain ⟨r', s, hs_li, hs_span⟩ := exists_fin_basis_of_span (F := F) α
  have hr_eq : r' = r := by
    have h1 : Module.finrank F (Submodule.span F (Set.range (α ∘ s))) = r' :=
      (finrank_span_eq_card hs_li).trans (Fintype.card_fin r')
    rw [hs_span, hspan_dim] at h1
    exact h1.symm
  subst hr_eq
  have hE_le : (⊤ : Submodule F E) ≤ Submodule.span F (Set.range (α ∘ s)) := fun e _ ↦ by
    have he := mul_dotProduct_mem_span_of_max_finrank hαC hβC hmax hdotα hs_li
      (e * (β ⬝ᵥ embedWord F E n ℓ)⁻¹)
    rwa [mul_assoc, inv_mul_cancel₀ hβ_dot_ne, mul_one] at he
  have hm_le : Module.finrank F E ≤ r := by
    calc Module.finrank F E
        = Module.finrank F (⊤ : Submodule F E) := (finrank_top F E).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range (α ∘ s))) := Submodule.finrank_mono hE_le
      _ = r := (finrank_span_eq_card hs_li).trans (Fintype.card_fin r)
  omega

/-- If `n ≤ Module.finrank F E`, then every `E`-subcode `C : Submodule E (Fin n → E)` contains a
codeword `α ∈ C` with `_root_.RankMetric.rowSupport F E α = rankSupport F (C : Set (Fin n → E))`.
-/
theorem exists_word_rowSupport_eq_rankSupport {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} (hn : n ≤ Module.finrank F E)
    (C : Submodule E (Fin n → E)) :
    ∃ α ∈ C, _root_.RankMetric.rowSupport F E α = rankSupport F (C : Set (Fin n → E)) := by
  rcases finite_or_infinite F with _ | _
  · exact exists_word_rowSupport_eq_rankSupport_finite hn C
  · exact exists_word_rowSupport_eq_rankSupport_infinite hn C

end BerhuyFaselGarotta

end RankMetric

end Papers.arxiv_2408_15592
