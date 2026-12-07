module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Ludwig, "Quotient Modules of Finite
   Length and Their Relation to Fredholm Elements in Semiprime Rings", arXiv:2404.09224 (v2),
   https://arxiv.org/abs/2404.09224v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2404_09224.CStarProjections
public import Papers.arxiv_2404_09224.CStarPureMaximal
public import Papers.arxiv_2404_09224.WeakFredholm

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2404_09224.FredholmIdeals
import TauCeti.RingTheory.Length

/-!
# Fredholm Theory in $C^*$-Algebras

Formalizes the main theorems of Section 5 of Niklas Ludwig, *"Quotient Modules of Finite Length
and Their Relation to Fredholm Elements in Semiprime Rings"*, `arXiv:2404.09224v2`:

- **Theorem L447 (`fin_gen_proj`)**: every finitely generated left ideal `L` of a unital
  $C^*$-algebra `A` such that `A ⧸ L` is Noetherian is a Fredholm left ideal.
- **Corollary L473**: every finitely generated Noetherian left `A`-module `M` of finite
  presentation decomposes as `M ≃ₗ[A] Π i : Fin n, L i` for left ideals `L i` of finite order.
- **Corollary L495 (`equiv_weak_semi`)** and **two-sided equivalence (`L54`, `L493`)**: in a unital
  $C^*$-algebra `A`, weak⁺-Fredholmness, semi⁺-Fredholmness, semisimplicity of
  `A ⧸ Ideal.span {a}`, and `varrhoL a < ⊤ ∧ IsClosed (A a)` are equivalent (`TFAE`), and an
  element `a : A` is weak-Fredholm if and only if it is Fredholm.
- **Definition L505 & Propositions L509, L522**: the complex codimension invariant
  `delta L = Module.length ℂ (A ⧸ (L + L*))`, its strict antitonicity on closed left ideals of
  finite `delta`, and semisimplicity of `A ⧸ L` whenever `L` is closed with `delta L < ⊤`.
- **Theorem L531**: equivalence (`TFAE`) of weak⁺-Fredholmness, semi⁺-Fredholmness, and
  `delta (Ideal.span {a}) < ⊤ ∧ IsClosed ((Ideal.span {a} : Ideal A) : Set A)`.

## Main declarations

- `Papers.arxiv_2404_09224.isFredholmLeftIdeal_of_fg_of_isNoetherian`: Theorem L447
  (`fin_gen_proj`).
- `Papers.arxiv_2404_09224.exists_pi_ideal_iso_of_isNoetherian_of_finitePresentation`:
  Corollary L473.
- `Papers.arxiv_2404_09224.cstar_weakPlusFredholm_tfae`: Corollary L495 (`equiv_weak_semi`).
- `Papers.arxiv_2404_09224.cstar_isWeakMinusFredholm_iff_isSemiMinusFredholm`,
  `Papers.arxiv_2404_09224.cstar_isWeakFredholm_iff_isFredholmElem`: right-handed and two-sided
  equivalence of weak-Fredholm and Fredholm elements in unital $C^*$-algebras (`L54`, `L493`).
- `Papers.arxiv_2404_09224.delta`: Definition L505.
- `Papers.arxiv_2404_09224.delta_anti`, `Papers.arxiv_2404_09224.eq_of_isClosed_of_delta_eq`:
  Proposition L509.
- `Papers.arxiv_2404_09224.isSemisimpleModule_quotient_of_isClosed_of_delta_lt_top`:
  Proposition L522.
- `Papers.arxiv_2404_09224.cstar_weakPlusFredholm_delta_tfae`: Theorem L531.

## Source correspondence

- `article.tex` (`arXiv:2404.09224v2`): Abstract (`L54`), Section 5,
  Theorem `fin_gen_proj` (`L447`), Corollary `L473`, two-sided Fredholm equivalence (`L493`),
  Corollary `equiv_weak_semi` (`L495`), Definition `L505`, Proposition `L509`, Proposition `L522`,
  and Theorem `L531`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open scoped InnerProductSpace List ComplexOrder

public section

section CStarMain

private lemma fg_of_le_of_fg_of_isNoetherian_quotient {A : Type*} [Ring A]
    {L I : Ideal A} (hLI : L ≤ I) (hfg : L.FG) (hnoeth : IsNoetherian A (A ⧸ L)) :
    I.FG := by
  obtain ⟨S₀, hS₀⟩ := hfg
  obtain ⟨S₁, hS₁⟩ := hnoeth.noetherian (Submodule.map L.mkQ I)
  have hmem : ∀ q ∈ S₁, ∃ x ∈ I, L.mkQ x = q := by
    intro q hq
    have hq_mem : q ∈ Submodule.map L.mkQ I := hS₁ ▸ Submodule.subset_span hq
    exact Submodule.mem_map.mp hq_mem
  choose lift hlift_mem hlift_mk using hmem
  classical
  let T : Finset A := S₀ ∪ S₁.attach.image fun q ↦ lift q.1 q.2
  refine ⟨T, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₀ | hx₁
    · exact hLI (hS₀ ▸ Submodule.subset_span hx₀)
    · rcases Finset.mem_image.mp hx₁ with ⟨q, _, rfl⟩
      exact hlift_mem q.1 q.2
  · intro x hx
    have hqx : L.mkQ x ∈ Submodule.span A (S₁ : Set (A ⧸ L)) := by
      rw [hS₁]
      exact Submodule.mem_map_of_mem hx
    rw [Submodule.mem_span_finset] at hqx
    rcases hqx with ⟨c, hc⟩
    let y : A := ∑ q ∈ S₁.attach, c q.1 • lift q.1 q.2
    have hyT : y ∈ Ideal.span (T : Set A) := by
      refine Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_attach S₁ q, rfl⟩))
    have hxyL : x - y ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
      have hmy : L.mkQ y = ∑ q ∈ S₁, c q • q := by
        simp only [y, map_sum, map_smul]
        have h1 : ∀ q : {q // q ∈ S₁}, c q.1 • L.mkQ (lift q.1 q.2) = c q.1 • q.1 := fun q ↦ by
          rw [hlift_mk q.1 q.2]
        simp_rw [h1]
        exact Finset.sum_attach S₁ fun q ↦ c q • q
      rw [hmy, hc.2]
    have hxyT : x - y ∈ Ideal.span (T : Set A) := by
      have hle : L ≤ Ideal.span (T : Set A) := by
        rw [← hS₀]
        exact Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
      exact hle hxyL
    simpa using Ideal.add_mem _ hxyT hyT

private lemma exists_idempotent_span_eq_of_fg_of_isNoetherian_quotient {A : Type*}
    [CStarAlgebra A] {L I : Ideal A} (hLI : L ≤ I) (hfg : L.FG)
    (hnoeth : IsNoetherian A (A ⧸ L)) :
    ∃ p : A, IsIdempotentElem p ∧ I = Ideal.span {p} := by
  let Icl : Ideal A := I.topologicalClosure
  have hLIcl : L ≤ Icl := le_trans hLI I.le_topologicalClosure
  have hcl_fg : Icl.FG := fg_of_le_of_fg_of_isNoetherian_quotient hLIcl hfg hnoeth
  obtain ⟨p, hp_proj, hp_span⟩ :=
    exists_isStarProjection_span_eq_of_isClosed_of_fg Icl I.isClosed_topologicalClosure hcl_fg
  have hp_mem : p ∈ I := by
    by_contra hp_not_I
    let K : Ideal A := I ⊔ Ideal.span {1 - p}
    have hK_ne_top : K ≠ ⊤ := by
      intro hKtop
      have h1K : (1 : A) ∈ K := hKtop ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1K with ⟨u, huI, v, hv, huv⟩
      rcases mem_ideal_span_singleton_iff.mp hv with ⟨r, rfl⟩
      have hu_cl : u ∈ Icl := I.le_topologicalClosure huI
      rw [hp_span, mem_ideal_span_singleton_iff] at hu_cl
      rcases hu_cl with ⟨s, rfl⟩
      have hp_eq_sp : p = s * p := by
        calc
          p = 1 * p := (one_mul p).symm
          _ = (s * p + r * (1 - p)) * p := by rw [huv]
          _ = s * (p * p) + r * (p - p * p) := by noncomm_ring
          _ = s * p := by rw [hp_proj.isIdempotentElem]; noncomm_ring
      exact hp_not_I (hp_eq_sp ▸ huI)
    obtain ⟨m, hm_max, hKm⟩ := Ideal.exists_le_maximal K hK_ne_top
    have : Nontrivial A := ⟨⟨1, 0, fun h10 ↦
      hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m (h10 ▸ m.zero_mem) isUnit_one)⟩⟩
    have : NormOneClass A := ⟨CStarRing.norm_one⟩
    have hm_closed : IsClosed (m : Set A) := isClosed_of_isMaximal m hm_max
    have hIm : I ≤ m := le_trans le_sup_left hKm
    have hIcl_m : Icl ≤ m := I.topologicalClosure_minimal hIm hm_closed
    have hpm : p ∈ m := hIcl_m (hp_span ▸ Ideal.mem_span_singleton_self p)
    have h1pm : 1 - p ∈ m :=
      le_trans le_sup_right hKm (Ideal.mem_span_singleton_self (1 - p))
    have h1m : (1 : A) ∈ m := by
      have h1 : (1 : A) = p + (1 - p) := by noncomm_ring
      rw [h1]
      exact m.add_mem hpm h1pm
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  refine ⟨p, hp_proj.isIdempotentElem, le_antisymm ?_ ?_⟩
  · exact le_trans I.le_topologicalClosure (hp_span ▸ le_rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hp_mem

/-- Every finitely generated left ideal `L` of a unital $C^*$-algebra `A` such that `A ⧸ L` is a
Noetherian left `A`-module is a Fredholm left ideal. -/
theorem isFredholmLeftIdeal_of_fg_of_isNoetherian {A : Type*} [CStarAlgebra A]
    {L : Ideal A} (hfg : L.FG) (hnoeth : IsNoetherian A (A ⧸ L)) :
    IsFredholmLeftIdeal L := by
  have hsp : IsSemiprimeRing A := isSemiprimeRing_of_cstarAlgebra A
  obtain ⟨e, he_id, he_span⟩ :=
    exists_idempotent_span_eq_of_fg_of_isNoetherian_quotient le_rfl hfg hnoeth
  have hss : IsSemisimpleModule A (A ⧸ L) := by
    refine { exists_isCompl := fun N ↦ ?_ }
    let I : Ideal A := Submodule.comap L.mkQ N
    have hLI : L ≤ I := fun x hx ↦ by
      change L.mkQ x ∈ N
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
      exact N.zero_mem
    obtain ⟨q, hq_id, hq_span⟩ :=
      exists_idempotent_span_eq_of_fg_of_isNoetherian_quotient hLI hfg hnoeth
    refine ⟨Submodule.map L.mkQ (Ideal.span {1 - q}), ⟨?_, ?_⟩⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro y hy
      rcases Submodule.mem_inf.mp hy with ⟨hyN, hyN'⟩
      rcases Submodule.mem_map.mp hyN' with ⟨z, hz1q, rfl⟩
      rcases mem_ideal_span_singleton_iff.mp hz1q with ⟨r, rfl⟩
      have hzI : r * (1 - q) ∈ I := hyN
      rw [hq_span, mem_ideal_span_singleton_iff] at hzI
      rcases hzI with ⟨s, hs⟩
      have hz0 : r * (1 - q) = 0 := by
        calc
          r * (1 - q) = (r * (1 - q)) * (1 - q) := by
            calc
              r * (1 - q) = r * (1 - q - (q - q * q)) := by rw [hq_id.eq]; noncomm_ring
              _ = (r * (1 - q)) * (1 - q) := by noncomm_ring
          _ = (s * q) * (1 - q) := by rw [← hs]
          _ = s * (q - q * q) := by noncomm_ring
          _ = 0 := by rw [hq_id.eq]; noncomm_ring
      rw [hz0, map_zero]
      exact Submodule.zero_mem ⊥
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := L.mkQ_surjective y
      have hxq : L.mkQ (x * q) ∈ N := by
        have hmemI : x * q ∈ I := by
          rw [hq_span]
          exact mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩
        exact hmemI
      have hx1q : L.mkQ (x * (1 - q)) ∈ Submodule.map L.mkQ (Ideal.span {1 - q}) :=
        Submodule.mem_map_of_mem (mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩)
      have hdecomp : L.mkQ x = L.mkQ (x * q) + L.mkQ (x * (1 - q)) := by
        rw [← map_add]
        congr 1
        noncomm_ring
      rw [hdecomp]
      exact Submodule.add_mem_sup hxq hx1q
  have h12 := (isSemisimpleModule_quotient_tfae L).out 1 2
  have hxi : xi L < ⊤ := (h12.mp hss).2
  have hL_1e : L = Ideal.span {1 - (1 - e)} := by
    rw [sub_sub_cancel]
    exact he_span
  have hlen_1e : Module.length A (Ideal.span {1 - e} : Ideal A) < ⊤ := by
    have heq := (quotientSpanOneSubEquiv (1 - e) he_id.one_sub).length_eq
    rw [← heq]
    have hquot_eq : (A ⧸ L) ≃ₗ[A] (A ⧸ (Ideal.span {1 - (1 - e)} : Ideal A)) :=
      Submodule.quotEquivOfEq L (Ideal.span {1 - (1 - e)}) hL_1e
    rw [← hquot_eq.length_eq]
    exact hxi
  have h1e_fin : IsFiniteOrder (Ideal.span {1 - e} : Ideal A) := by
    rw [isFiniteOrder_iff_isFiniteLength_ideal, ← Module.length_ne_top_iff]
    exact hlen_1e.ne
  have h1e_soc : 1 - e ∈ TauCeti.socle A A := by
    rcases h1e_fin with ⟨k, m, hm_simp, hm_eq⟩
    have hmem : 1 - e ∈ (⨆ i : Fin k, m i : Ideal A) :=
      hm_eq ▸ Ideal.mem_span_singleton_self (1 - e)
    exact (iSup_le fun i ↦ TauCeti.le_socle (hm_simp i)) hmem
  exact isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr
    ⟨1 - e, h1e_soc, he_id.one_sub, hL_1e⟩

private lemma isProjective_ideal_span_idempotent {A : Type*} [Ring A]
    {e : A} (he : IsIdempotentElem e) :
    Module.Projective A (Ideal.span {e} : Ideal A) := by
  let L₁ : Ideal A := Ideal.span {e}
  let L₂ : Ideal A := Ideal.span {1 - e}
  let φ : A →ₗ[A] (L₁ × L₂) :=
    { toFun := fun x ↦
        (⟨x * e, mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩⟩,
         ⟨x * (1 - e), mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩⟩)
      map_add' := fun x y ↦ by
        ext <;> simp [add_mul]
      map_smul' := fun r x ↦ by
        ext <;> simp [smul_eq_mul, mul_assoc] }
  let ψ : (L₁ × L₂) →ₗ[A] A :=
    { toFun := fun p ↦ (p.1 : A) + (p.2 : A)
      map_add' := fun p q ↦ by simp [add_add_add_comm]
      map_smul' := fun r p ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
          smul_eq_mul, mul_add] }
  have eProd : A ≃ₗ[A] (L₁ × L₂) :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := φ.map_smul
      invFun := ψ
      left_inv := fun x ↦ by
        change x * e + x * (1 - e) = x
        noncomm_ring
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
        rcases mem_ideal_span_singleton_iff.mp hu with ⟨r, rfl⟩
        rcases mem_ideal_span_singleton_iff.mp hv with ⟨s, rfl⟩
        ext
        · change (r * e + s * (1 - e)) * e = r * e
          calc
            (r * e + s * (1 - e)) * e = r * (e * e) + s * (e - e * e) := by noncomm_ring
            _ = r * e := by rw [he.eq]; noncomm_ring
        · change (r * e + s * (1 - e)) * (1 - e) = s * (1 - e)
          calc
            (r * e + s * (1 - e)) * (1 - e)
                = r * (e - e * e) + s * (1 - 2 • e + e * e) := by noncomm_ring
            _ = s * (1 - e) := by rw [he.eq]; noncomm_ring }
  have : Module.Projective A (L₁ × L₂) := Module.Projective.of_equiv eProd
  exact Module.Projective.of_split (LinearMap.inl A L₁ L₂) (LinearMap.fst A L₁ L₂)
    (by ext x; rfl)

private theorem exists_pi_ideal_iso_same_univ.{u} {A : Type u} [CStarAlgebra A] :
    ∀ (n : ℕ) {M : Type u} [AddCommGroup M] [Module A M] [IsNoetherian A M]
      [Module.FinitePresentation A M] (s : Fin n → M),
      Submodule.span A (Set.range s) = ⊤ →
        ∃ L : Fin n → Ideal A, (∀ i, IsFiniteOrder (L i)) ∧
          Nonempty (M ≃ₗ[A] (Π i : Fin n, L i)) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ s hs
    have hsub : Subsingleton M := ⟨fun x y ↦ by
      have hspan0 : Submodule.span A (Set.range s) = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, _⟩
        exact Fin.elim0 i
      have hx : x = 0 := (Submodule.mem_bot A).mp (hspan0 ▸ hs ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot A).mp (hspan0 ▸ hs ▸ Submodule.mem_top)
      exact hx.trans hy.symm⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ⟨?_⟩⟩
    exact
      { toFun := fun _ i ↦ Fin.elim0 i
        map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
        map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | succ n ih =>
    intro M _ _ _ _ s hs
    let φ : (Fin (n + 1) → A) →ₗ[A] M :=
      { toFun := fun x ↦ ∑ i : Fin (n + 1), x i • s i
        map_add' := fun x y ↦ by
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp [mul_smul, Finset.smul_sum] }
    have hφ_surj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [φ]
    let E : Submodule A (Fin (n + 1) → A) := LinearMap.ker φ
    have hE_fg : E.FG := Module.FinitePresentation.fg_ker φ hφ_surj
    let π : (Fin (n + 1) → A) →ₗ[A] A := LinearMap.proj (Fin.last n)
    let I : Ideal A := Submodule.map π E
    have hI_fg : I.FG := hE_fg.map π
    let eM : ((Fin (n + 1) → A) ⧸ E) ≃ₗ[A] M := LinearMap.quotKerEquivOfSurjective φ hφ_surj
    have hNoeth_quotE : IsNoetherian A ((Fin (n + 1) → A) ⧸ E) :=
      isNoetherian_of_linearEquiv eM.symm
    let qMap : ((Fin (n + 1) → A) ⧸ E) →ₗ[A] (A ⧸ I) :=
      Submodule.liftQ E (I.mkQ.comp π) fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_map_of_mem hx
    have hqMap_surj : Function.Surjective qMap := by
      intro q
      obtain ⟨a, rfl⟩ := I.mkQ_surjective q
      refine ⟨E.mkQ (Pi.single (Fin.last n) a), ?_⟩
      change I.mkQ (π (Pi.single (Fin.last n) a)) = I.mkQ a
      simp [π]
    have hNoeth_AI : IsNoetherian A (A ⧸ I) :=
      isNoetherian_of_surjective qMap (LinearMap.range_eq_top.mpr hqMap_surj)
    have hFredI : IsFredholmLeftIdeal I := isFredholmLeftIdeal_of_fg_of_isNoetherian hI_fg hNoeth_AI
    have hsp : IsSemiprimeRing A := isSemiprimeRing_of_cstarAlgebra A
    obtain ⟨p, hp_soc, hp_id, hI_eq⟩ :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hFredI
    let Llast : Ideal A := Ideal.span {p}
    have hLlast_fin : IsFiniteOrder Llast :=
      isFiniteOrder_of_le_socle_of_fg
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_soc))
        (Submodule.fg_span_singleton p)
    have : Module.Projective A Llast := isProjective_ideal_span_idempotent hp_id
    have : Module.Projective A I := hI_eq ▸ isProjective_ideal_span_idempotent hp_id.one_sub
    let F : Submodule A (Fin (n + 1) → A) := LinearMap.ker π
    let πE : E →ₗ[A] I := π.restrict fun x hx ↦ Submodule.mem_map_of_mem hx
    have hπE_surj : Function.Surjective πE := by
      rintro ⟨a, ha⟩
      rcases Submodule.mem_map.mp ha with ⟨x, hxE, rfl⟩
      exact ⟨⟨x, hxE⟩, rfl⟩
    obtain ⟨secE, hsecE⟩ := Module.projective_lifting_property πE LinearMap.id hπE_surj
    let K : Submodule A E := LinearMap.ker πE
    have hK_fg : K.FG := by
      let projK : E →ₗ[A] K :=
        { toFun := fun u ↦ ⟨u - secE (πE u), by
            have h1 : πE (secE (πE u)) = πE u := LinearMap.congr_fun hsecE (πE u)
            rw [LinearMap.mem_ker, map_sub, h1, sub_self]⟩
          map_add' := fun u v ↦ by
            ext
            simp [sub_add_sub_comm]
          map_smul' := fun r u ↦ by
            ext
            simp [smul_sub] }
      have hprojK_surj : Function.Surjective projK := by
        rintro ⟨k, hk⟩
        refine ⟨k, Subtype.ext ?_⟩
        have hk0 : πE k = 0 := hk
        simp [projK, hk0]
      have htopK : (⊤ : Submodule A K).FG := by
        rw [← LinearMap.range_eq_top.mpr hprojK_surj, LinearMap.range_eq_map]
        exact ((Submodule.fg_top E).mpr hE_fg).map projK
      exact (Submodule.fg_top K).mp htopK
    let eF : (Fin n → A) ≃ₗ[A] F :=
      { toFun := fun y ↦ ⟨Fin.snoc y 0, by simp [F, π]⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp)
        map_smul' := fun r y ↦ Subtype.ext (by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp)
        invFun := fun z ↦ Fin.init z.1
        left_inv := fun y ↦ by
          ext i
          simp
        right_inv := fun z ↦ Subtype.ext (by
          have hz : z.1 (Fin.last n) = 0 := z.2
          simpa [hz] using (Fin.snoc_init_self z.1)) }
    let E' : Submodule A (Fin n → A) :=
      (K.map E.subtype).comap (F.subtype.comp eF.toLinearMap)
    have hE'_fg : E'.FG := by
      have hmap_eq : Submodule.map (F.subtype.comp eF.toLinearMap) E' = K.map E.subtype := by
        refine le_antisymm (Submodule.map_comap_le _ _) ?_
        rintro _ ⟨k, hkK, rfl⟩
        have hkF : ((k : E) : Fin (n + 1) → A) ∈ F := congrArg Subtype.val hkK
        refine ⟨eF.symm ⟨(k : E).1, hkF⟩, ?_, ?_⟩
        · change F.subtype (eF (eF.symm ⟨(k : E).1, hkF⟩)) ∈ K.map E.subtype
          rw [eF.apply_symm_apply]
          exact ⟨k, hkK, rfl⟩
        · change F.subtype (eF (eF.symm ⟨(k : E).1, hkF⟩)) = (k : E).1
          rw [eF.apply_symm_apply]
          rfl
      have hmap_fg : (Submodule.map (F.subtype.comp eF.toLinearMap) E').FG := by
        rw [hmap_eq]
        exact hK_fg.map E.subtype
      exact Submodule.fg_of_fg_map_injective (F.subtype.comp eF.toLinearMap)
        (F.injective_subtype.comp eF.injective) hmap_fg
    let M' := (Fin n → A) ⧸ E'
    let ιM' : M' →ₗ[A] ((Fin (n + 1) → A) ⧸ E) :=
      Submodule.liftQ E' (E.mkQ.comp (F.subtype.comp eF.toLinearMap)) fun y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rcases hy with ⟨k, _, hkeq⟩
        exact hkeq ▸ k.2
    have hιM'_inj : Function.Injective ιM' := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨y, rfl⟩ := E'.mkQ_surjective q
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hπ0 : πE ⟨F.subtype (eF y), hq⟩ = 0 := Subtype.ext (eF y).2
      exact ⟨⟨F.subtype (eF y), hq⟩, hπ0, rfl⟩
    have : IsNoetherian A M' :=
      isNoetherian_of_injective (eM.toLinearMap.comp ιM') (eM.injective.comp hιM'_inj)
    have : Module.FinitePresentation A M' :=
      Module.finitePresentation_of_surjective E'.mkQ E'.mkQ_surjective (by
        rw [Submodule.ker_mkQ]; exact hE'_fg)
    let eLlast : (A ⧸ I) ≃ₗ[A] Llast :=
      (Submodule.quotEquivOfEq I (Ideal.span {1 - p}) hI_eq).trans
        (quotientSpanOneSubEquiv p hp_id)
    let pM : M →ₗ[A] Llast := eLlast.toLinearMap.comp (qMap.comp eM.symm.toLinearMap)
    have hpM_surj : Function.Surjective pM :=
      eLlast.surjective.comp (hqMap_surj.comp eM.symm.surjective)
    obtain ⟨secM, hsecM⟩ := Module.projective_lifting_property pM LinearMap.id hpM_surj
    have hker_pM : LinearMap.ker pM = LinearMap.range (eM.toLinearMap.comp ιM') := by
      ext m
      obtain ⟨u, rfl⟩ := eM.surjective m
      obtain ⟨x, rfl⟩ := E.mkQ_surjective u
      simp only [pM, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        eM.symm_apply_apply, EmbeddingLike.map_eq_zero_iff, LinearMap.mem_range]
      change I.mkQ (π x) = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hπx
        rcases Submodule.mem_map.mp hπx with ⟨e₀, he₀E, he₀π⟩
        have hx_sub_F : x - e₀ ∈ F := by
          rw [LinearMap.mem_ker, map_sub, he₀π, sub_self]
        refine ⟨E'.mkQ (eF.symm ⟨x - e₀, hx_sub_F⟩), congrArg eM ?_⟩
        change E.mkQ (F.subtype (eF (eF.symm ⟨x - e₀, hx_sub_F⟩))) = E.mkQ x
        rw [eF.apply_symm_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
        simpa [sub_sub_cancel] using E.neg_mem he₀E
      · rintro ⟨q', hq'⟩
        have hq'_eq : ιM' q' = E.mkQ x := eM.injective (by simpa using hq')
        obtain ⟨y, rfl⟩ := E'.mkQ_surjective q'
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq'_eq
        have hdiff : x - F.subtype (eF y) ∈ E := by
          convert E.neg_mem hq'_eq using 1
          abel
        have hπ_eq : π x = π (x - F.subtype (eF y)) := by
          rw [map_sub]
          have h0 : π (F.subtype (eF y)) = 0 := (eF y).2
          rw [h0, sub_zero]
        rw [hπ_eq]
        exact Submodule.mem_map_of_mem hdiff
    let f : M' →ₗ[A] M := eM.toLinearMap.comp ιM'
    have hf_inj : Function.Injective f := eM.injective.comp hιM'_inj
    have hex_split : ∀ m : M, ∃ q' : M', f q' = m - secM (pM m) := by
      intro m
      have hmem : m - secM (pM m) ∈ LinearMap.range f := by
        have hsecM_m : pM (secM (pM m)) = pM m := LinearMap.congr_fun hsecM (pM m)
        rw [← hker_pM, LinearMap.mem_ker, map_sub, hsecM_m, sub_self]
      exact hmem
    let eSplit : M ≃ₗ[A] (M' × Llast) :=
      { toFun := fun m ↦ (Classical.choose (hex_split m), pM m)
        map_add' := fun m₁ m₂ ↦ by
          refine Prod.ext (hf_inj ?_) (map_add pM m₁ m₂)
          have h1 := Classical.choose_spec (hex_split (m₁ + m₂))
          have h2 := Classical.choose_spec (hex_split m₁)
          have h3 := Classical.choose_spec (hex_split m₂)
          change f (Classical.choose (hex_split (m₁ + m₂))) =
            f (Classical.choose (hex_split m₁) + Classical.choose (hex_split m₂))
          rw [map_add f, h1, h2, h3, map_add pM, map_add secM]
          abel
        map_smul' := fun r m ↦ by
          refine Prod.ext (hf_inj ?_) (map_smul pM r m)
          have h1 := Classical.choose_spec (hex_split (r • m))
          have h2 := Classical.choose_spec (hex_split m)
          change f (Classical.choose (hex_split (r • m))) =
            f (r • Classical.choose (hex_split m))
          rw [map_smul f, h1, h2, map_smul pM, map_smul secM, smul_sub]
        invFun := fun p' ↦ f p'.1 + secM p'.2
        left_inv := fun m ↦ by
          have h1 := Classical.choose_spec (hex_split m)
          change f (Classical.choose (hex_split m)) + secM (pM m) = m
          rw [h1, sub_add_cancel]
        right_inv := fun ⟨q', l⟩ ↦ by
          have hq'0 : pM (f q') = 0 := by
            rw [← LinearMap.mem_ker, hker_pM]
            exact ⟨q', rfl⟩
          have hsecM_l : pM (secM l) = l := LinearMap.congr_fun hsecM l
          refine Prod.ext (hf_inj ?_) ?_
          · have h1 := Classical.choose_spec (hex_split (f q' + secM l))
            change f (Classical.choose (hex_split (f q' + secM l))) = f q'
            rw [h1, map_add, hq'0, zero_add, hsecM_l, add_sub_cancel_right]
          · change pM (f q' + secM l) = l
            rw [map_add, hq'0, zero_add, hsecM_l] }
    let s' : Fin n → M' := fun i ↦ E'.mkQ (Pi.single i 1)
    have hs' : Submodule.span A (Set.range s') = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨y, rfl⟩ := E'.mkQ_surjective q
      have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : A) := by
        ext j
        simp [Pi.single_apply]
      rw [hy, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨L', hL'fin, ⟨eM'⟩⟩ := ih s' hs'
    let L_all : Fin (n + 1) → Ideal A := Fin.snoc (α := fun _ ↦ Ideal A) L' Llast
    refine ⟨L_all, ?_, ⟨?_⟩⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [L_all] using hLlast_fin
      · intro j
        simpa [L_all] using hL'fin j
    · let toFunVal : (M' × Llast) → Fin (n + 1) → A := fun p' i ↦
        Fin.lastCases (p'.2 : A) (fun j ↦ (eM' p'.1 j : A)) i
      have htoFunMem : ∀ (p' : M' × Llast) (i : Fin (n + 1)), toFunVal p' i ∈ L_all i := by
        intro p' i
        refine Fin.lastCases ?_ ?_ i
        · simp only [L_all, toFunVal, Fin.snoc_last, Fin.lastCases_last]
          exact p'.2.2
        · intro j
          simp only [L_all, toFunVal, Fin.snoc_castSucc, Fin.lastCases_castSucc]
          exact (eM' p'.1 j).2
      let eSnoc : (M' × Llast) ≃ₗ[A] (Π i : Fin (n + 1), L_all i) :=
        { toFun := fun p' i ↦ ⟨toFunVal p' i, htoFunMem p' i⟩
          map_add' := fun p₁ p₂ ↦ funext fun i ↦ Subtype.ext (by
            refine Fin.lastCases ?_ ?_ i
            · simp [toFunVal]
            · intro j
              simp [toFunVal])
          map_smul' := fun r p' ↦ funext fun i ↦ Subtype.ext (by
            refine Fin.lastCases ?_ ?_ i
            · simp [toFunVal]
            · intro j
              simp [toFunVal])
          invFun := fun f ↦
            (eM'.symm (fun j ↦ ⟨(f j.castSucc : A), by
                have hj := (f j.castSucc).2
                simp only [L_all, Fin.snoc_castSucc] at hj
                exact hj⟩),
             ⟨(f (Fin.last n) : A), by
                have hlast := (f (Fin.last n)).2
                simp only [L_all, Fin.snoc_last] at hlast
                exact hlast⟩)
          left_inv := fun p' ↦ by
            ext
            · have harg : (fun j : Fin n ↦
                  (⟨toFunVal p' j.castSucc, by
                      have hj := htoFunMem p' j.castSucc
                      simp only [L_all, Fin.snoc_castSucc] at hj
                      exact hj⟩ : L' j)) = eM' p'.1 := by
                ext j
                simp [toFunVal]
              change eM'.symm _ = p'.1
              rw [harg, eM'.symm_apply_apply]
            · simp [toFunVal]
          right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by
            refine Fin.lastCases ?_ ?_ i
            · simp [toFunVal]
            · intro j
              have harg : (fun k : Fin n ↦
                  (⟨(f k.castSucc : A), by
                      have hk := (f k.castSucc).2
                      simp only [L_all, Fin.snoc_castSucc] at hk
                      exact hk⟩ : L' k)) =
                  eM' (eM'.symm fun k : Fin n ↦
                    (⟨(f k.castSucc : A), by
                        have hk := (f k.castSucc).2
                        simp only [L_all, Fin.snoc_castSucc] at hk
                        exact hk⟩ : L' k)) :=
                (eM'.apply_symm_apply _).symm
              simp only [toFunVal, Fin.lastCases_castSucc]
              rw [eM'.apply_symm_apply]) }
      exact eSplit.trans eSnoc

/-- Let `M` be a Noetherian left `A`-module of finite presentation over a unital $C^*$-algebra
`A`. If `M` is generated by `n` elements, there exist left ideals of finite order
`L : Fin n → Ideal A` such that `M ≃ₗ[A] Π i : Fin n, L i`. -/
theorem exists_pi_ideal_iso_of_isNoetherian_of_finitePresentation {A : Type*} [CStarAlgebra A]
    {M : Type*} [AddCommGroup M] [Module A M] [IsNoetherian A M]
    [Module.FinitePresentation A M] {n : ℕ} (s : Fin n → M)
    (hs : Submodule.span A (Set.range s) = ⊤) :
    ∃ L : Fin n → Ideal A, (∀ i, IsFiniteOrder (L i)) ∧ Nonempty (M ≃ₗ[A] (Π i : Fin n, L i)) := by
  let φ : (Fin n → A) →ₗ[A] M :=
    { toFun := fun x ↦ ∑ i : Fin n, x i • s i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [mul_smul, Finset.smul_sum] }
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [φ]
  let eM : ((Fin n → A) ⧸ LinearMap.ker φ) ≃ₗ[A] M := LinearMap.quotKerEquivOfSurjective φ hφ_surj
  have : IsNoetherian A ((Fin n → A) ⧸ LinearMap.ker φ) :=
    isNoetherian_of_linearEquiv eM.symm
  have : Module.FinitePresentation A ((Fin n → A) ⧸ LinearMap.ker φ) :=
    (eM.finitePresentation_iff).mpr inferInstance
  let s₀ : Fin n → ((Fin n → A) ⧸ LinearMap.ker φ) := fun i ↦ eM.symm (s i)
  have hs₀ : Submodule.span A (Set.range s₀) = ⊤ := by
    have hrng : Set.range s₀ = eM.symm '' Set.range s := Set.range_comp eM.symm s
    have hmap : Submodule.map eM.symm.toLinearMap (Submodule.span A (Set.range s)) =
        Submodule.span A (Set.range s₀) := by
      rw [Submodule.map_span, hrng]
      rfl
    rw [← hmap, hs, Submodule.map_top]
    exact LinearEquiv.range eM.symm
  obtain ⟨L, hL_fin, ⟨e₀⟩⟩ := exists_pi_ideal_iso_same_univ n s₀ hs₀
  exact ⟨L, hL_fin, ⟨eM.symm.trans e₀⟩⟩

/-- In a unital $C^*$-algebra `A`, the following assertions are equivalent for any `a : A`:
1. `a` is weak⁺-Fredholm (`IsWeakPlusFredholm a`);
2. `a` is semi⁺-Fredholm (`IsSemiPlusFredholm a`);
3. `A ⧸ (Ideal.span {a} : Ideal A)` is a semisimple left `A`-module;
4. `varrhoL a < ⊤` and the principal left ideal `Ideal.span {a}` is norm-closed. -/
theorem cstar_weakPlusFredholm_tfae {A : Type*} [CStarAlgebra A] (a : A) :
    [IsWeakPlusFredholm a,
     IsSemiPlusFredholm a,
     IsSemisimpleModule A (A ⧸ (Ideal.span {a} : Ideal A)),
     varrhoL a < ⊤ ∧ IsClosed ((Ideal.span {a} : Ideal A) : Set A)].TFAE := by
  have hsp : IsSemiprimeRing A := isSemiprimeRing_of_cstarAlgebra A
  let La : Ideal A := Ideal.span {a}
  tfae_have 1 → 2 := fun hweak ↦ by
    have hfl : IsFiniteLength A (A ⧸ La) := Module.length_ne_top_iff.mp hweak.ne
    have : IsNoetherian A (A ⧸ La) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    have hfred : IsFredholmLeftIdeal La :=
      isFredholmLeftIdeal_of_fg_of_isNoetherian (Submodule.fg_span_singleton a) inferInstance
    exact isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mpr hfred
  tfae_have 2 → 3 := fun hsemi ↦ by
    have hfred : IsFredholmLeftIdeal La :=
      isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mp hsemi
    exact hfred.isSemisimpleModule_quotient
  tfae_have 3 → 1 := fun hss ↦ by
    have h12 := (isSemisimpleModule_quotient_tfae La).out 1 2
    exact (h12.mp hss).2
  tfae_have 2 → 4 := fun hsemi ↦ by
    have hfred : IsFredholmLeftIdeal La :=
      isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mp hsemi
    have h12 := (isFredholmLeftIdeal_tfae La).out 1 2
    have hvar : varrhoL a < ⊤ := (h12.mp hfred).2
    obtain ⟨p, _, hp_id, hp_eq⟩ := exists_idempotent_span_one_sub_of_isSemiPlusFredholm hsemi
    have hclosed : IsClosed (La : Set A) := by
      have hset : (La : Set A) = {x : A | x * (1 - p) = x} := by
        ext x
        dsimp only [La]
        rw [SetLike.mem_coe, hp_eq, mem_span_singleton_iff_of_idemp hp_id.one_sub]
        rfl
      rw [hset]
      exact isClosed_eq (continuous_id.mul continuous_const) continuous_id
    exact ⟨hvar, hclosed⟩
  tfae_have 4 → 2 := fun ⟨hvar, hclosed⟩ ↦ by
    obtain ⟨e, he_proj, he_eq⟩ :=
      exists_isStarProjection_span_eq_of_isClosed_of_fg La hclosed (Submodule.fg_span_singleton a)
    have h1e_id : IsIdempotentElem (1 - e) := he_proj.isIdempotentElem.one_sub
    have h1e_eq : La = Ideal.span {1 - (1 - e)} := by
      rw [sub_sub_cancel]
      exact he_eq
    have hRfin : IsRightFiniteOrder (ran (La : Set A)) := by
      rw [isRightFiniteOrder_iff_isFiniteLength_rightIdeal, ← Module.length_ne_top_iff]
      exact hvar.ne
    obtain ⟨q', hq'_soc, _, hq'_ran⟩ :=
      exists_idempotent_rightSpan_eq_of_isRightFiniteOrder hRfin
    have h1e_ran : 1 - e ∈ ran (La : Set A) := by
      rw [he_eq]
      intro z hz
      rcases mem_ideal_span_singleton_iff.mp hz with ⟨r, rfl⟩
      calc
        (r * e) * (1 - e) = r * (e - e * e) := by noncomm_ring
        _ = 0 := by rw [he_proj.isIdempotentElem]; noncomm_ring
    have h1e_soc : 1 - e ∈ TauCeti.socle A A := by
      have h1e_span : 1 - e ∈ (Submodule.span Aᵐᵒᵖ {q'} : Submodule Aᵐᵒᵖ A) := hq'_ran ▸ h1e_ran
      rcases mem_rightSpan_singleton_iff.mp h1e_span with ⟨t, ht⟩
      rw [← ht]
      exact (isTwoSided_socle A).mul_mem_of_left t hq'_soc
    have hfred : IsFredholmLeftIdeal La :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨1 - e, h1e_soc, h1e_id, h1e_eq⟩
    exact isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mpr hfred
  tfae_finish

private lemma xiR_eq_xiL_star {A : Type*} [Ring A] [StarRing A] (a : A) :
    xiR a = xiL (star a) := by
  let σ : A →+* Aᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (star x)
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [star_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [star_add] }
  have _ : RingHomSurjective σ := ⟨fun y ↦ ⟨star y.unop, by simp [σ]⟩⟩
  let Lsa : Ideal A := Ideal.span {star a}
  let Ra : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {a}
  let f₀ : A →ₛₗ[σ] (A ⧸ Ra) :=
    { toFun := fun x ↦ Ra.mkQ (star x)
      map_add' := fun x y ↦ by rw [star_add, map_add]
      map_smul' := fun r x ↦ by
        change Ra.mkQ (star (r * x)) = (MulOpposite.op (star r)) • Ra.mkQ (star x)
        rw [star_mul, ← Ra.mkQ.map_smul]
        rfl }
  have hker : Lsa ≤ LinearMap.ker f₀ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    change Ra.mkQ (star (star a)) = 0
    rw [star_star, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  let f : (A ⧸ Lsa) →ₛₗ[σ] (A ⧸ Ra) := Submodule.liftQ Lsa f₀ hker
  have hf_bij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Lsa.mkQ_surjective u
      obtain ⟨y, rfl⟩ := Lsa.mkQ_surjective v
      have hsub : f (Lsa.mkQ (x - y)) = 0 := by
        rw [Lsa.mkQ.map_sub, f.map_sub, huv, sub_self]
      change Ra.mkQ (star (x - y)) = 0 at hsub
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
      rcases mem_rightSpan_singleton_iff.mp hsub with ⟨t, ht⟩
      have hxy : x - y ∈ Lsa := by
        rw [mem_ideal_span_singleton_iff]
        refine ⟨star t, ?_⟩
        have hst := congrArg star ht
        simpa [star_mul, star_star] using hst
      have hmk0 : Lsa.mkQ (x - y) = 0 := (Submodule.Quotient.mk_eq_zero Lsa).mpr hxy
      rw [map_sub, sub_eq_zero] at hmk0
      exact hmk0
    · obtain ⟨y, rfl⟩ := Ra.mkQ_surjective q
      refine ⟨Lsa.mkQ (star y), ?_⟩
      change Ra.mkQ (star (star y)) = Ra.mkQ y
      rw [star_star]
  rw [xiR_def, rightXi_def, xiL_def, xi_def]
  exact (LinearMap.length_eq_of_bijective f hf_bij).symm

private lemma star_mem_socle_iff {A : Type*} [Ring A] [StarRing A] [IsSemiprimeRing A] (s : A) :
    star s ∈ TauCeti.socle A A ↔ s ∈ TauCeti.socle A A := by
  suffices h : ∀ x ∈ TauCeti.socle A A, star x ∈ TauCeti.socle A A from
    ⟨fun hxs ↦ star_star s ▸ h (star s) hxs, h s⟩
  let σ : A →+* Aᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (star x)
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [star_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [star_add] }
  have _ : RingHomSurjective σ := ⟨fun y ↦ ⟨star y.unop, by simp [σ]⟩⟩
  let g : A →ₛₗ[σ] A :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by
        change star (r * x) = MulOpposite.op (star r) • star x
        rw [star_mul]; rfl }
  let J : Ideal A :=
    { carrier := {x : A | star x ∈ TauCeti.socle A A}
      add_mem' := fun {u v} hu hv ↦ by
        change star (u + v) ∈ TauCeti.socle A A
        rw [star_add]
        exact (TauCeti.socle A A).add_mem hu hv
      zero_mem' := by simp
      smul_mem' := fun r {u} hu ↦ by
        change star (r * u) ∈ TauCeti.socle A A
        rw [star_mul]
        exact (isTwoSided_socle A).mul_mem_of_left (star r) hu }
  have hle : TauCeti.socle A A ≤ J := by
    refine TauCeti.socle_le fun m hm x hxm ↦ ?_
    let m' : Submodule Aᵐᵒᵖ A := Submodule.map g m
    let gm : m →ₛₗ[σ] m' :=
      { toFun := fun y ↦ ⟨star y.1, ⟨y.1, y.2, rfl⟩⟩
        map_add' := fun u v ↦ Subtype.ext (star_add u.1 v.1)
        map_smul' := fun r u ↦ Subtype.ext (by
          change star (r * u.1) = MulOpposite.op (star r) • star u.1
          rw [star_mul]; rfl) }
    have hgm_bij : Function.Bijective gm :=
      ⟨fun u v huv ↦ Subtype.ext (star_injective (congrArg Subtype.val huv)),
       fun ⟨_, z, hzm, rfl⟩ ↦ ⟨⟨z, hzm⟩, rfl⟩⟩
    have hm'_simp : IsSimpleModule Aᵐᵒᵖ m' := by
      rw [← Module.length_eq_one_iff, ← LinearMap.length_eq_of_bijective gm hgm_bij]
      exact @Module.length_eq_one A _ _ _ _ hm
    have hstar_rsoc : star x ∈ TauCeti.socle Aᵐᵒᵖ A :=
      TauCeti.le_socle hm'_simp ⟨x, hxm, rfl⟩
    exact (mem_socle_iff_mem_rightSocle).mpr hstar_rsoc
  exact fun x hx ↦ hle hx

/-- In a unital $C^*$-algebra `A`, an element `a : A` is weak⁻-Fredholm if and only if it is
semi⁻-Fredholm. -/
theorem cstar_isWeakMinusFredholm_iff_isSemiMinusFredholm {A : Type*} [CStarAlgebra A] (a : A) :
    IsWeakMinusFredholm a ↔ IsSemiMinusFredholm a := by
  have hsp : IsSemiprimeRing A := isSemiprimeRing_of_cstarAlgebra A
  have hweak : IsWeakMinusFredholm a ↔ IsWeakPlusFredholm (star a) := by
    rw [isWeakMinusFredholm_iff, isWeakPlusFredholm_iff, xiR_eq_xiL_star]
  have hsemi : IsSemiMinusFredholm a ↔ IsSemiPlusFredholm (star a) := by
    rw [isSemiMinusFredholm_iff, isSemiPlusFredholm_iff]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨star b, ?_⟩
      have hst : star (1 - a * b) = 1 - star b * star a := by simp [star_sub, star_mul]
      exact hst ▸ (star_mem_socle_iff (1 - a * b)).mpr hb
    · rintro ⟨b, hb⟩
      refine ⟨star b, ?_⟩
      have hst : star (1 - b * star a) = 1 - a * star b := by simp [star_sub, star_mul]
      exact hst ▸ (star_mem_socle_iff (1 - b * star a)).mpr hb
  rw [hweak, hsemi]
  exact (cstar_weakPlusFredholm_tfae (star a)).out 1 2

/-- In a unital $C^*$-algebra `A`, an element `a : A` is weak-Fredholm (that is, both `A ⧸ A a`
and `A ⧸ a A` have finite module length) if and only if `a` is Fredholm. -/
theorem cstar_isWeakFredholm_iff_isFredholmElem {A : Type*} [CStarAlgebra A] (a : A) :
    IsWeakFredholm a ↔ IsFredholmElem a := by
  rw [isWeakFredholm_iff, isFredholmElem_iff_semiPlus_and_semiMinus]
  exact and_congr ((cstar_weakPlusFredholm_tfae a).out 1 2)
    (cstar_isWeakMinusFredholm_iff_isSemiMinusFredholm a)

/-- Complex codimension invariant `delta L = Module.length ℂ (A ⧸ (L + L*))` of a left ideal `L`
in a unital $C^*$-algebra `A` (`⊤` when `A ⧸ (L + L*)` is infinite-dimensional over `ℂ`). -/
@[expose] noncomputable def delta {A : Type*} [CStarAlgebra A] (L : Ideal A) : ℕ∞ :=
  Module.length ℂ
    (A ⧸ (L.restrictScalars ℂ ⊔
      Submodule.map (starLinearEquiv ℂ).toLinearMap (L.restrictScalars ℂ)))

/-- Unfolding lemma for `delta`. -/
@[simp]
theorem delta_def {A : Type*} [CStarAlgebra A] (L : Ideal A) :
    delta L = Module.length ℂ
      (A ⧸ (L.restrictScalars ℂ ⊔
        Submodule.map (starLinearEquiv ℂ).toLinearMap (L.restrictScalars ℂ))) :=
  rfl

private noncomputable def idealPlusStar {A : Type*} [CStarAlgebra A] (L : Ideal A) :
    Submodule ℂ A :=
  L.restrictScalars ℂ ⊔ Submodule.map (starLinearEquiv ℂ).toLinearMap (L.restrictScalars ℂ)

private lemma idealPlusStar_mono {A : Type*} [CStarAlgebra A] {L₁ L₂ : Ideal A}
    (h : L₁ ≤ L₂) : idealPlusStar L₁ ≤ idealPlusStar L₂ :=
  sup_le_sup (Submodule.restrictScalars_mono ℂ h)
    (Submodule.map_mono (Submodule.restrictScalars_mono ℂ h))

/-- Antitonicity of `delta` on left ideals of a unital $C^*$-algebra. -/
theorem delta_anti {A : Type*} [CStarAlgebra A] {L₁ L₂ : Ideal A} (h : L₁ ≤ L₂) :
    delta L₂ ≤ delta L₁ :=
  TauCeti.length_quotient_anti (idealPlusStar_mono h)

/-- If `L₁ ≤ L₂` are left ideals of a unital $C^*$-algebra `A` with `L₁` norm-closed and
`delta L₁ = delta L₂ < ⊤`, then `L₁ = L₂`. -/
theorem eq_of_isClosed_of_delta_eq {A : Type*} [CStarAlgebra A] {L₁ L₂ : Ideal A}
    (hL₁ : IsClosed (L₁ : Set A)) (hle : L₁ ≤ L₂)
    (heq : delta L₁ = delta L₂) (hfin : delta L₁ < ⊤) :
    L₁ = L₂ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let W₁ := idealPlusStar L₁
  let W₂ := idealPlusStar L₂
  have hW_le : W₁ ≤ W₂ := idealPlusStar_mono hle
  let π : (A ⧸ W₁) →ₗ[ℂ] (A ⧸ W₂) := Submodule.factor hW_le
  have hπ_surj : Function.Surjective π := Submodule.factor_surjective hW_le
  have hlen_eq : Module.length ℂ (A ⧸ W₁) = Module.length ℂ (A ⧸ W₂) := heq
  have hfl : IsFiniteLength ℂ (A ⧸ W₁) := Module.length_ne_top_iff.mp hfin.ne
  have hπ_inj : Function.Injective π :=
    TauCeti.injective_of_surjective_of_length_eq hπ_surj (hlen_eq ▸ hfin.ne) hlen_eq
  have hW_eq : W₁ = W₂ := by
    apply le_antisymm hW_le
    intro x hx
    have h0 : π (W₁.mkQ x) = 0 := by
      change W₂.mkQ x = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₂).mpr hx]
    have hmem : W₁.mkQ x ∈ LinearMap.ker π := h0
    rw [LinearMap.ker_eq_bot.mpr hπ_inj, Submodule.mem_bot, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hmem
    exact hmem
  apply le_antisymm hle
  intro x hxL₂
  by_contra hx_not_L₁
  obtain ⟨φ, hf_pure, hL₁_le, hx_not_ker⟩ :=
    exists_pureState_leftKernelIdeal_ge_not_mem hL₁ hx_not_L₁
  have hxW₁ : x ∈ W₁ := hW_eq ▸ Submodule.mem_sup_left hxL₂
  rcases Submodule.mem_sup.mp hxW₁ with ⟨u, huL₁, v', hv', rfl⟩
  rcases Submodule.mem_map.mp hv' with ⟨v, hvL₁, rfl⟩
  have hφ_ker : ∀ z ∈ leftKernelIdeal φ hf_pure.1, φ z = 0 :=
    fun _ hz ↦ CStarAlgebra.map_eq_zero_of_mem_leftKernel hf_pure.1 hz
  have hxx_L₂ : star (u + star v) * (u + star v) ∈ L₂ :=
    L₂.mul_mem_left (star (u + star v)) hxL₂
  have hxxW₁ : star (u + star v) * (u + star v) ∈ W₁ :=
    hW_eq ▸ Submodule.mem_sup_left hxx_L₂
  rcases Submodule.mem_sup.mp hxxW₁ with ⟨u₂, hu₂L₁, v₂', hv₂', heq_xx⟩
  rcases Submodule.mem_map.mp hv₂' with ⟨v₂, hv₂L₁, rfl⟩
  have hφ_xx : φ (star (u + star v) * (u + star v)) = 0 := by
    let ω := TauCeti.stateToPositiveLinearMap φ hf_pure.1
    have h1 : φ v₂ = ⟪ω.gnsVector, ω.gnsStarAlgHom v₂ ω.gnsVector⟫_ℂ := by
      have h := ω.inner_gnsStarAlgHom_gnsVector 1 v₂
      rw [TauCeti.stateToPositiveLinearMap_apply, map_one, one_apply_eq_self, star_one, one_mul]
        at h
      exact h.symm
    have h2 : φ (star v₂) = ⟪ω.gnsStarAlgHom v₂ ω.gnsVector, ω.gnsVector⟫_ℂ := by
      have h := ω.inner_gnsStarAlgHom_gnsVector v₂ 1
      rw [TauCeti.stateToPositiveLinearMap_apply, map_one, one_apply_eq_self, mul_one] at h
      exact h.symm
    have hstar : φ (star v₂) = star (φ v₂) := by
      rw [h1, h2, Complex.star_def, inner_conj_symm]
    have heq_xx' : u₂ + star v₂ = star (u + star v) * (u + star v) := heq_xx
    rw [← heq_xx', map_add, hφ_ker u₂ (hL₁_le hu₂L₁), hstar, hφ_ker v₂ (hL₁_le hv₂L₁)]
    simp
  exact hx_not_ker hφ_xx

private lemma length_quotient_le_delta_of_isClosed {A : Type*} [CStarAlgebra A] :
    ∀ (d : ℕ) (K : Ideal A), IsClosed (K : Set A) → delta K ≤ (d : ℕ∞) →
      Module.length A (A ⧸ K) ≤ (d : ℕ∞) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro d
  induction d with
  | zero =>
    intro K hK hdelta
    have h0 : delta K = 0 := le_antisymm hdelta bot_le
    have htop_delta : delta (⊤ : Ideal A) = 0 := by
      rw [delta_def]
      refine Module.length_eq_zero_iff.mpr ⟨fun u v ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (idealPlusStar (⊤ : Ideal A)).mkQ_surjective u
      obtain ⟨y, rfl⟩ := (idealPlusStar (⊤ : Ideal A)).mkQ_surjective v
      change (idealPlusStar (⊤ : Ideal A)).mkQ x = (idealPlusStar (⊤ : Ideal A)).mkQ y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact Submodule.mem_sup_left Submodule.mem_top
    have hKtop : K = ⊤ :=
      eq_of_isClosed_of_delta_eq hK le_top
        (h0.trans htop_delta.symm) (h0 ▸ WithTop.coe_lt_top 0)
    have hlen0 : Module.length A (A ⧸ K) = 0 :=
      Module.length_eq_zero_iff.mpr (by rw [hKtop]; infer_instance)
    rw [hlen0]
    exact le_rfl
  | succ d ih =>
    intro K hK hdelta
    by_cases hle_d : delta K ≤ (d : ℕ∞)
    · exact (ih K hK hle_d).trans (by exact_mod_cast Nat.le_succ d)
    have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop' ↦ by
      have htop_delta : delta (⊤ : Ideal A) = 0 := by
        rw [delta_def]
        refine Module.length_eq_zero_iff.mpr ⟨fun u v ↦ ?_⟩
        obtain ⟨x, rfl⟩ := (idealPlusStar (⊤ : Ideal A)).mkQ_surjective u
        obtain ⟨y, rfl⟩ := (idealPlusStar (⊤ : Ideal A)).mkQ_surjective v
        change (idealPlusStar (⊤ : Ideal A)).mkQ x = (idealPlusStar (⊤ : Ideal A)).mkQ y
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact Submodule.mem_sup_left Submodule.mem_top
      rw [htop', htop_delta] at hle_d
      exact hle_d bot_le
    let S : Set (Ideal A) := {K' : Ideal A | IsClosed (K' : Set A) ∧ K < K'}
    let μ : Ideal A → ℕ := fun K' ↦ (delta K').toNat
    have hfinK : delta K < ⊤ := lt_of_le_of_lt hdelta (WithTop.coe_lt_top (d + 1))
    have hfin_all : ∀ K' ∈ S, delta K' ≠ ⊤ := fun K' hK' ↦
      (lt_of_le_of_lt (delta_anti hK'.2.le) hfinK).ne
    have htop_mem : (⊤ : Ideal A) ∈ S := ⟨isClosed_univ, hK_lt⟩
    let V : Set ℕ := μ '' S
    have hV_ne : V.Nonempty := ⟨μ ⊤, ⊤, htop_mem, rfl⟩
    have hV_sub : V ⊆ Set.Iic (μ K) := by
      rintro _ ⟨K', hK', rfl⟩
      exact ENat.toNat_le_toNat (delta_anti hK'.2.le) hfinK.ne
    have hV_fin : V.Finite := (Set.finite_Iic (μ K)).subset hV_sub
    let F_V : Finset ℕ := hV_fin.toFinset
    have hFV_ne : F_V.Nonempty := hV_fin.toFinset_nonempty.mpr hV_ne
    have hmax_mem : F_V.max' hFV_ne ∈ V := hV_fin.mem_toFinset.mp (Finset.max'_mem F_V hFV_ne)
    obtain ⟨K₁, hK₁_mem, hK₁_μ⟩ := hmax_mem
    have hK₁_max : ∀ K' ∈ S, μ K' ≤ μ K₁ := fun K' hK' ↦ by
      rw [hK₁_μ]
      exact Finset.le_max' F_V (μ K') (hV_fin.mem_toFinset.mpr ⟨K', hK', rfl⟩)
    have hK₁_closed : IsClosed (K₁ : Set A) := hK₁_mem.1
    have hK_lt_K₁ : K < K₁ := hK₁_mem.2
    have hdelta_K₁_lt : delta K₁ < delta K := by
      refine lt_of_le_of_ne (delta_anti hK_lt_K₁.le) fun heq ↦ ?_
      exact hK_lt_K₁.ne
        (eq_of_isClosed_of_delta_eq hK hK_lt_K₁.le heq.symm hfinK)
    have hdelta_K₁_le : delta K₁ ≤ (d : ℕ∞) := by
      have hlt_succ : delta K₁ < ((d + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le hdelta_K₁_lt hdelta
      exact Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hlt_succ)
    obtain ⟨b, hbK₁, hbK⟩ := IsConcreteLE.exists_of_lt hK_lt_K₁
    obtain ⟨φ, hf_pure, hK_le_ker, hb_not_ker⟩ :=
      exists_pureState_leftKernelIdeal_ge_not_mem hK hbK
    let M : Ideal A := leftKernelIdeal φ hf_pure.1
    have hb_not_M : b ∉ M := hb_not_ker
    have hM_max : M.IsMaximal := isMaximal_leftKernel φ hf_pure
    have hM_closed : IsClosed (M : Set A) := isClosed_leftKernelIdeal φ hf_pure.1
    have hK₁M_eq : K₁ ⊓ M = K := by
      refine le_antisymm ?_ (le_inf hK_lt_K₁.le hK_le_ker)
      by_contra hnot_le
      have hK_lt_inf : K < K₁ ⊓ M :=
        lt_of_le_of_ne (le_inf hK_lt_K₁.le hK_le_ker) (fun heq ↦ hnot_le (heq ▸ le_rfl))
      have hinf_S : K₁ ⊓ M ∈ S := ⟨hK₁_closed.inter hM_closed, hK_lt_inf⟩
      have hlt_inf : K₁ ⊓ M < K₁ := lt_of_le_of_ne inf_le_left fun heq ↦
        hb_not_M (by rw [← heq] at hbK₁; exact hbK₁.2)
      have hdelta_gt : delta K₁ < delta (K₁ ⊓ M) := by
        refine lt_of_le_of_ne (delta_anti inf_le_left) fun heq ↦ ?_
        exact hlt_inf.ne
          (eq_of_isClosed_of_delta_eq (hK₁_closed.inter hM_closed) inf_le_left
            heq.symm (lt_of_le_of_lt (delta_anti hK_lt_inf.le) hfinK))
      have hle_μ : μ (K₁ ⊓ M) ≤ μ K₁ := hK₁_max (K₁ ⊓ M) hinf_S
      have hlt_nat : μ K₁ < μ (K₁ ⊓ M) := by
        have h1 := ENat.natCast_toNat (hfin_all K₁ hK₁_mem)
        have h2 := ENat.natCast_toNat (hfin_all (K₁ ⊓ M) hinf_S)
        have hlt_cast : ((μ K₁ : ℕ) : ℕ∞) < ((μ (K₁ ⊓ M) : ℕ) : ℕ∞) := by
          rw [h1, h2]
          exact hdelta_gt
        exact Nat.cast_lt.mp hlt_cast
      exact not_lt_of_ge hle_μ hlt_nat
    have hK₁M_top : K₁ ⊔ M = ⊤ :=
      (hM_max.out.le_iff.mp le_sup_right).resolve_right fun heq ↦
        hb_not_M (by
          have hmem : b ∈ K₁ ⊔ M := Submodule.mem_sup_left hbK₁
          rw [heq] at hmem
          exact hmem)
    let KM : Submodule A A := K
    let K₁M : Submodule A A := K₁
    let N : Submodule A (A ⧸ K) := Submodule.map K.mkQ K₁M
    have hN_simp : IsSimpleModule A N := by
      let ψ : K₁M →ₗ[A] (A ⧸ M) := M.mkQ.comp K₁M.subtype
      have hψ_ker : LinearMap.ker ψ = KM.comap K₁M.subtype := by
        ext ⟨x, hxK₁⟩
        simp only [ψ, KM, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [← hK₁M_eq]
        exact ⟨fun hxM ↦ ⟨hxK₁, hxM⟩, fun hx ↦ hx.2⟩
      have hψ_surj : Function.Surjective ψ := by
        intro q
        obtain ⟨x, rfl⟩ := M.mkQ_surjective q
        have hx_sup : x ∈ K₁ ⊔ M := hK₁M_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hx_sup with ⟨u, huK₁, v, hvM, rfl⟩
        refine ⟨⟨u, huK₁⟩, ?_⟩
        change M.mkQ u = M.mkQ (u + v)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        simpa using M.neg_mem hvM
      have e₁ : (K₁M ⧸ KM.comap K₁M.subtype) ≃ₗ[A] (A ⧸ M) :=
        (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
      let φK : K₁M →ₗ[A] N :=
        { toFun := fun x ↦ ⟨K.mkQ x.1, Submodule.mem_map_of_mem x.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add K.mkQ _ _)
          map_smul' := fun r x ↦ Subtype.ext (map_smul K.mkQ r x.1) }
      have hφK_ker : LinearMap.ker φK = KM.comap K₁M.subtype := by
        ext ⟨x, _⟩
        simp [φK, KM, LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hφK_surj : Function.Surjective φK := by
        rintro ⟨_, ⟨x, hxK₁, rfl⟩⟩
        exact ⟨⟨x, hxK₁⟩, rfl⟩
      have e₂ : (K₁M ⧸ KM.comap K₁M.subtype) ≃ₗ[A] N :=
        (Submodule.quotEquivOfEq _ _ hφK_ker.symm).trans
          (LinearMap.quotKerEquivOfSurjective φK hφK_surj)
      exact (LinearEquiv.isSimpleModule_iff (e₁.symm.trans e₂)).mp
        (isSimpleModule_quotient_iff_isMaximal.mpr hM_max)
    let pK₁ : (A ⧸ K) →ₗ[A] (A ⧸ K₁) := K.liftQ K₁.mkQ ((Submodule.ker_mkQ K₁).symm ▸ hK_lt_K₁.le)
    have hpK₁_surj : Function.Surjective pK₁ := by
      intro q
      obtain ⟨x, rfl⟩ := K₁.mkQ_surjective q
      exact ⟨K.mkQ x, rfl⟩
    have hker_pK₁ : LinearMap.ker pK₁ = N := by
      ext q
      obtain ⟨x, rfl⟩ := K.mkQ_surjective q
      simp only [pK₁, N, K₁M, LinearMap.mem_ker, Submodule.liftQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map,
        Submodule.Quotient.eq]
      constructor
      · intro hxK₁
        exact ⟨x, hxK₁, sub_self x ▸ K.zero_mem⟩
      · rintro ⟨y, hyK₁, hyx⟩
        have : x = y - (y - x) := by abel
        rw [this]
        exact K₁.sub_mem hyK₁ (hK_lt_K₁.le hyx)
    let eQuotK₁ : ((A ⧸ K) ⧸ N) ≃ₗ[A] (A ⧸ K₁) :=
      (Submodule.quotEquivOfEq N (LinearMap.ker pK₁) hker_pK₁.symm).trans
        (LinearMap.quotKerEquivOfSurjective pK₁ hpK₁_surj)
    have hex := Module.length_eq_add_of_exact N.subtype N.mkQ
      N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    rw [hex, @Module.length_eq_one A _ _ _ _ hN_simp, eQuotK₁.length_eq]
    have hih := ih K₁ hK₁_closed hdelta_K₁_le
    calc
      (1 : ℕ∞) + Module.length A (A ⧸ K₁) ≤ (1 : ℕ∞) + (d : ℕ∞) := add_le_add_right hih 1
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- If `L` is a norm-closed left ideal of a unital $C^*$-algebra `A` with `delta L < ⊤`, then
`A ⧸ L` is a semisimple left `A`-module. -/
theorem isSemisimpleModule_quotient_of_isClosed_of_delta_lt_top {A : Type*} [CStarAlgebra A]
    {L : Ideal A} (hL : IsClosed (L : Set A))
    (hdelta : delta L < ⊤) :
    IsSemisimpleModule A (A ⧸ L) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hdelta.ne
  have hlen : Module.length A (A ⧸ L) ≤ (d : ℕ∞) :=
    length_quotient_le_delta_of_isClosed d L hL hd.ge
  have hxi : xi L < ⊤ := lt_of_le_of_lt hlen (WithTop.coe_lt_top d)
  have h12 := (isSemisimpleModule_quotient_tfae L).out 1 2
  exact h12.mpr ⟨(isClosed_iff_exists_iInf_isMaximal L).mp hL, hxi⟩

/-- In a unital $C^*$-algebra `A`, the following statements are equivalent for any `a : A`:
1. `a` is weak⁺-Fredholm (`IsWeakPlusFredholm a`);
2. `a` is semi⁺-Fredholm (`IsSemiPlusFredholm a`);
3. `delta (Ideal.span {a}) < ⊤` and `Ideal.span {a}` is norm-closed. -/
theorem cstar_weakPlusFredholm_delta_tfae {A : Type*} [CStarAlgebra A] (a : A) :
    [IsWeakPlusFredholm a,
     IsSemiPlusFredholm a,
     delta (Ideal.span {a}) < ⊤ ∧ IsClosed ((Ideal.span {a} : Ideal A) : Set A)].TFAE := by
  have hsp : IsSemiprimeRing A := isSemiprimeRing_of_cstarAlgebra A
  let La : Ideal A := Ideal.span {a}
  tfae_have 1 ↔ 2 := (cstar_weakPlusFredholm_tfae a).out 1 2
  tfae_have 2 → 3 := fun hsemi ↦ by
    have hfred : IsFredholmLeftIdeal La :=
      isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mp hsemi
    obtain ⟨p, hp_soc, hp_id, hLa_1p⟩ :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hfred
    obtain ⟨q, hq_soc, hq_proj, h1p_1q⟩ :=
      exists_isStarProjection_socle_span_one_sub hp_soc hp_id
    have hLa_1q : La = Ideal.span {1 - q} := hLa_1p.trans h1p_1q
    have hclosed : IsClosed (La : Set A) := by
      have hset : (La : Set A) = {x : A | x * (1 - q) = x} := by
        ext x
        rw [SetLike.mem_coe, hLa_1q,
          mem_span_singleton_iff_of_idemp hq_proj.isIdempotentElem.one_sub]
        rfl
      rw [hset]
      exact isClosed_eq (continuous_id.mul continuous_const) continuous_id
    have hfin_corner : FiniteDimensional ℂ hq_proj.corner :=
      finiteDimensional_corner_of_mem_socle hq_soc hq_proj
    let W := idealPlusStar La
    let φ : hq_proj.corner →ₗ[ℂ] (A ⧸ W) :=
      { toFun := fun w ↦ W.mkQ (w : A)
        map_add' := fun w₁ w₂ ↦ map_add W.mkQ _ _
        map_smul' := fun c w ↦ map_smul W.mkQ c (w : A) }
    have hφ_surj : Function.Surjective φ := by
      intro u
      obtain ⟨x, rfl⟩ := W.mkQ_surjective u
      obtain ⟨y, hy, z, hz, w, hw, rfl⟩ := peirce_decomposition_of_span_one_sub hq_proj hLa_1q x
      refine ⟨⟨w, hw⟩, ?_⟩
      change W.mkQ w = W.mkQ (y + z + w)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hyz : y + z ∈ W := by
        refine Submodule.add_mem_sup hy ?_
        rcases mem_rightSpan_singleton_iff.mp hz with ⟨r, rfl⟩
        have hmem_map :
            star (star r * a) ∈ (La.restrictScalars ℂ).map (starLinearEquiv ℂ).toLinearMap :=
          ⟨star r * a, Ideal.mul_mem_left La (star r) (Ideal.mem_span_singleton_self a), rfl⟩
        have heq_star : star (star r * a) = star a * r := by
          rw [star_mul, star_star]
        rw [← heq_star]
        exact hmem_map
      have hdiff : w - (y + z + w) = -(y + z) := by abel
      rw [hdiff]
      exact W.neg_mem hyz
    have hfin_quot : FiniteDimensional ℂ (A ⧸ W) :=
      LinearMap.finiteDimensional_of_surjective φ (LinearMap.range_eq_top.mpr hφ_surj)
    have hlen_lt : delta La < ⊤ := by
      rw [delta_def]
      change Module.length ℂ (A ⧸ W) < ⊤
      rw [Module.length_eq_finrank]
      exact WithTop.coe_lt_top (Module.finrank ℂ (A ⧸ W))
    exact ⟨hlen_lt, hclosed⟩
  tfae_have 3 → 1 := fun ⟨hdelta, hclosed⟩ ↦ by
    have hss : IsSemisimpleModule A (A ⧸ La) :=
      isSemisimpleModule_quotient_of_isClosed_of_delta_lt_top hclosed hdelta
    have h31 := (cstar_weakPlusFredholm_tfae a).out 3 1
    exact h31.mp hss
  tfae_finish

end CStarMain

section NonVacuity

-- Intended-domain non-vacuity checks on non-degenerate elements in `CStarMatrix` and `B(ℓ²(ℕ))`
-- without opening `scoped CStarAlgebra` (verifying bare `[CStarAlgebra A]` typeclass synthesis).
private example :
    ∃ a : CStarMatrix (Fin 2) (Fin 2) ℂ,
      a ≠ 0 ∧ ¬ IsUnit a ∧
      ⊥ < (Ideal.span {a} : Ideal (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      (Ideal.span {a} : Ideal (CStarMatrix (Fin 2) (Fin 2) ℂ)) < ⊤ ∧
      IsWeakFredholm a ∧ IsFredholmElem a ∧
      delta (Ideal.span {a} : Ideal (CStarMatrix (Fin 2) (Fin 2) ℂ)) < ⊤ ∧
      IsSemiMaximal (Ideal.span {a} : Ideal (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  let A₂ := CStarMatrix (Fin 2) (Fin 2) ℂ
  let qM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) 0 1
  let q : A₂ := CStarMatrix.ofMatrixRingEquiv qM
  let a : A₂ := 1 - q
  have hqM_id : qM * qM = qM := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qM]
  have hqa : q * a = 0 := by
    apply CStarMatrix.ofMatrixRingEquiv.symm.injective
    simp [a, q, mul_sub, hqM_id]
  have haq : a * q = 0 := by
    apply CStarMatrix.ofMatrixRingEquiv.symm.injective
    simp [a, q, sub_mul, hqM_id]
  have ha11 : a 1 1 = 1 := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - qM 1 1 = 1
    simp [qM]
  have hq00 : q 0 0 = 1 := by
    change qM 0 0 = 1
    simp [qM]
  have hfinA₂ : FiniteDimensional ℂ A₂ :=
    LinearEquiv.finiteDimensional
      (CStarMatrix.ofMatrixₗ (R := ℂ) (m := Fin 2) (n := Fin 2) (A := ℂ))
  have hweakL : IsWeakPlusFredholm a := by
    rw [isWeakPlusFredholm_iff, xiL_def, xi_def]
    let La : Ideal A₂ := Ideal.span {a}
    have hfinLa : FiniteDimensional ℂ (A₂ ⧸ La) :=
      LinearMap.finiteDimensional_of_surjective (La.mkQ.restrictScalars ℂ)
        (LinearMap.range_eq_top.mpr La.mkQ_surjective)
    have hle :=
      Submodule.length_le_length_restrictScalars ℂ (⊤ : Submodule A₂ (A₂ ⧸ La))
    rw [Module.length_top] at hle
    have htopC : ((⊤ : Submodule A₂ (A₂ ⧸ La)).restrictScalars ℂ) =
        (⊤ : Submodule ℂ (A₂ ⧸ La)) := rfl
    rw [htopC, Module.length_top, @Module.length_eq_finrank ℂ (A₂ ⧸ La) _ _ _ hfinLa] at hle
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)
  have hweakR : IsWeakMinusFredholm a := by
    rw [isWeakMinusFredholm_iff, xiR_eq_xiL_star]
    have hstar_q : star q = q := by
      have hq_sa : q = CStarMatrix.ofMatrixStarAlgEquiv qM := rfl
      rw [hq_sa, ← map_star]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qM]
    have hstar_a : star a = a := by simp [a, star_sub, hstar_q]
    rw [hstar_a]
    exact hweakL
  have h13d := (cstar_weakPlusFredholm_delta_tfae a).out 1 3 rfl rfl
  have hd_cl := h13d.mp hweakL
  refine ⟨a, ?_, ?_, ?_, ?_, ⟨hweakL, hweakR⟩,
    (cstar_isWeakFredholm_iff_isFredholmElem a).mp ⟨hweakL, hweakR⟩,
    hd_cl.1, (isSemiMaximal_iff_isClosed _).mpr hd_cl.2⟩
  · intro ha0
    have h11 : a 1 1 = 0 := by rw [ha0]; rfl
    exact one_ne_zero (ha11.symm.trans h11)
  · rintro ⟨u, hu⟩
    have hq0 : q = 0 := by
      have h1 := congrArg (fun x : A₂ ↦ q * x * (↑u⁻¹ : A₂)) hu
      simpa [mul_assoc, hqa] using h1
    have h00 : q 0 0 = 0 := by rw [hq0]; rfl
    exact one_ne_zero (hq00.symm.trans h00)
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have ha_mem : a ∈ (⊥ : Ideal A₂) := hbot ▸ Ideal.mem_span_singleton_self a
    rw [Submodule.mem_bot] at ha_mem
    have h11 : a 1 1 = 0 := by rw [ha_mem]; rfl
    exact one_ne_zero (ha11.symm.trans h11)
  · rw [lt_top_iff_ne_top]
    intro htop
    have h1_mem : (1 : A₂) ∈ Ideal.span {a} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := mem_ideal_span_singleton_iff.mp h1_mem
    have hq0 : q = 0 := by
      calc
        q = 1 * q := (one_mul q).symm
        _ = (r * a) * q := by rw [← hr]
        _ = r * (a * q) := mul_assoc r a q
        _ = 0 := by rw [haq, mul_zero]
    have h00 : q 0 0 = 0 := by rw [hq0]; rfl
    exact one_ne_zero (hq00.symm.trans h00)

-- Non-degenerate infinite-dimensional non-semisimple C*-algebra witness `B(ℓ²(ℕ))`:
-- `TauCeti.socle B B ≠ ⊤`, and the co-rank-1 projection `P = 1 - rankOne e₀ e₀` satisfies
-- `P ≠ 0`, `¬ IsUnit P`, `⊥ < Ideal.span {P} < ⊤`, `xiL P = 1`, `IsFredholmElem P`, and
-- `delta (Ideal.span {P}) < ⊤`.
private example :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let B := H →L[ℂ] H
    TauCeti.socle B B ≠ ⊤ ∧
    ∃ P : B,
      P ≠ 0 ∧ ¬ IsUnit P ∧
      ⊥ < (Ideal.span {P} : Ideal B) ∧ (Ideal.span {P} : Ideal B) < ⊤ ∧
      xiL P = 1 ∧ IsWeakFredholm P ∧ IsFredholmElem P ∧
      delta (Ideal.span {P} : Ideal B) < ⊤ := by
  intro H B
  have hsp : IsSemiprimeRing B := isSemiprimeRing_of_cstarAlgebra B
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    simp [e, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  have he_ne : ∀ n : ℕ, e n ≠ 0 := fun n h0 ↦ by
    have hn := he_norm n
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have he_inner : ∀ m n : ℕ, ⟪e m, e n⟫_ℂ = if m = n then 1 else 0 := fun m n ↦ by
    rw [lp.inner_single_left]
    by_cases hmn : m = n
    · subst hmn; simp [e]
    · simp [e, hmn]
  have hsoc_ne_top : TauCeti.socle B B ≠ ⊤ := by
    intro htop
    have h1_soc : (1 : B) ∈ TauCeti.socle B B := htop ▸ Submodule.mem_top
    have h1_proj : IsStarProjection (1 : B) := IsStarProjection.one (R := B)
    have hfin1 : FiniteDimensional ℂ h1_proj.corner :=
      finiteDimensional_corner_of_mem_socle h1_soc h1_proj
    let ψ : B ≃ₗ[ℂ] h1_proj.corner :=
      { toFun := fun T ↦ ⟨T, by rw [h1_proj.mem_corner_iff, one_mul, mul_one]⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ B := FiniteDimensional.of_injective ψ.toLinearMap ψ.injective
    let Ndim : ℕ := Module.finrank ℂ B + 1
    let fam : Fin Ndim → B := fun k ↦ InnerProductSpace.rankOne ℂ (e k.1) (e 0)
    have hli : LinearIndependent ℂ fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum k
      have happ0 : (∑ j : Fin Ndim, c j • fam j) (e 0) = 0 := by rw [hsum]; rfl
      rw [sum_apply] at happ0
      have hterm_op : ∀ j : Fin Ndim, (c j • fam j) (e 0) = c j • e j.1 := fun j ↦ by
        change c j • (InnerProductSpace.rankOne ℂ (e j.1) (e 0) (e 0)) = c j • e j.1
        rw [InnerProductSpace.rankOne_apply, he_inner 0 0]
        simp
      have hvec : ∑ j : Fin Ndim, c j • e j.1 = 0 := by
        simpa [hterm_op] using happ0
      have hcoord : ∀ s : Finset (Fin Ndim),
          ((∑ j ∈ s, c j • e j.1 : H) : ℕ → ℂ) k.1 = ∑ j ∈ s, c j * (e j.1 k.1) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a t hat ih =>
          rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, ih]
      have hk0 : ((∑ j : Fin Ndim, c j • e j.1 : H) : ℕ → ℂ) k.1 = 0 := by
        rw [hvec]; rfl
      rw [hcoord Finset.univ] at hk0
      have hterm_c : ∀ j ∈ (Finset.univ : Finset (Fin Ndim)),
          c j * (e j.1 k.1) = if j = k then c k else 0 := fun j _ ↦ by
        by_cases hjk : j = k
        · subst hjk; simp [e]
        · have hjval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
          simp [e, Pi.single_eq_of_ne (Ne.symm hjval), hjk]
      rw [Finset.sum_congr rfl hterm_c, Finset.sum_ite_eq' Finset.univ k] at hk0
      simpa using hk0
    have hcard_le : Fintype.card (Fin Ndim) ≤ Module.finrank ℂ B := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le
    omega
  let Q : B := InnerProductSpace.rankOne ℂ (e 0) (e 0)
  have hQ_proj : IsStarProjection Q := InnerProductSpace.isStarProjection_rankOne_self (he_norm 0)
  have hQ_ne : Q ≠ 0 := InnerProductSpace.rankOne_ne_zero (he_ne 0) (he_ne 0)
  let P : B := 1 - Q
  have hP_proj : IsStarProjection P := hQ_proj.one_sub
  have hPe1 : P (e 1) = e 1 := by
    change e 1 - InnerProductSpace.rankOne ℂ (e 0) (e 0) (e 1) = e 1
    rw [InnerProductSpace.rankOne_apply, he_inner 0 1]
    simp
  have hP_ne : P ≠ 0 := fun h0 ↦ he_ne 1 (by rw [← hPe1, h0]; rfl)
  have hP_not_unit : ¬ IsUnit P := by
    rintro ⟨u, hu⟩
    have hQP : Q * P = 0 := by
      calc
        Q * P = Q * 1 - Q * Q := mul_sub Q 1 Q
        _ = 0 := by rw [mul_one, hQ_proj.isIdempotentElem.eq, sub_self]
    have hQ0 : Q = 0 := by
      have h1 := congrArg (fun x : B ↦ Q * x * (↑u⁻¹ : B)) hu
      simpa [mul_assoc, hQP] using h1
    exact hQ_ne hQ0
  have hspan_gt_bot : ⊥ < (Ideal.span {P} : Ideal B) := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : P ∈ (⊥ : Ideal B) := hbot ▸ Ideal.mem_span_singleton_self P
    rw [Submodule.mem_bot] at hmem
    exact hP_ne hmem
  have hspan_lt_top : (Ideal.span {P} : Ideal B) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1_mem : (1 : B) ∈ Ideal.span {P} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := mem_ideal_span_singleton_iff.mp h1_mem
    have hPQ : P * Q = 0 := by
      calc
        P * Q = Q - Q * Q := by rw [sub_mul, one_mul]
        _ = 0 := by rw [hQ_proj.isIdempotentElem.eq, sub_self]
    have hQ0 : Q = 0 := by
      calc
        Q = 1 * Q := (one_mul Q).symm
        _ = (r * P) * Q := by rw [← hr]
        _ = r * (P * Q) := mul_assoc r P Q
        _ = 0 := by rw [hPQ, mul_zero]
    exact hQ_ne hQ0
  have hQ_simple : IsSimpleModule B (Ideal.span {Q} : Ideal B) := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨⟨0, ⟨Q, Ideal.mem_span_singleton_self Q⟩, fun h0 ↦
      hQ_ne (congrArg Subtype.val h0.symm)⟩, ?_⟩
    rintro ⟨T, hT_span⟩ hT_ne ⟨U, hU_span⟩
    have hTQ : T * Q = T :=
      (mem_span_singleton_iff_of_idemp hQ_proj.isIdempotentElem).mp hT_span
    have hTe0_ne : T (e 0) ≠ 0 := by
      intro h0
      apply hT_ne
      apply Subtype.ext
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change T x = 0
      have hx : T x = T (Q x) := (congrArg (fun (F : B) ↦ F x) hTQ).symm
      have hQx : Q x = ⟪e 0, x⟫_ℂ • e 0 := InnerProductSpace.rankOne_apply (e 0) (e 0) x
      rw [hx, hQx, map_smul, h0, smul_zero]
    let v : H := T (e 0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hTe0_ne
    let S : B := ((‖v‖ : ℂ) ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ (e 0) v
    have hST : S * T = Q := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hQx : Q x = ⟪e 0, x⟫_ℂ • e 0 := InnerProductSpace.rankOne_apply (e 0) (e 0) x
      have hTx : T x = ⟪e 0, x⟫_ℂ • v := by
        calc
          T x = (T * Q) x := by rw [hTQ]
          _ = T (Q x) := rfl
          _ = ⟪e 0, x⟫_ℂ • v := by rw [hQx, map_smul]
      have hvv : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
      have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_norm_pos.ne'
      have hv2_ne : (‖v‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
      change S (T x) = Q x
      rw [hTx, map_smul, hQx]
      have hSv : S v = e 0 := by
        change ((‖v‖ : ℂ) ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ (e 0) v v = e 0
        rw [InnerProductSpace.rankOne_apply, hvv, smul_smul, inv_mul_cancel₀ hv2_ne, one_smul]
      rw [hSv]
    obtain ⟨R, rfl⟩ := mem_ideal_span_singleton_iff.mp hU_span
    refine ⟨R * S, Subtype.ext ?_⟩
    change (R * S) * T = R * Q
    rw [mul_assoc, hST]
  have hQ_soc : Q ∈ TauCeti.socle B B :=
    TauCeti.le_socle hQ_simple (Ideal.mem_span_singleton_self Q)
  have hxiP : xiL P = 1 := by
    rw [xiL_def, xi_def]
    have eQuot := quotientSpanOneSubEquiv Q hQ_proj.isIdempotentElem
    rw [eQuot.length_eq]
    exact @Module.length_eq_one B _ _ _ _ hQ_simple
  have hfredL : IsFredholmLeftIdeal (Ideal.span {P} : Ideal B) :=
    isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr
      ⟨Q, hQ_soc, hQ_proj.isIdempotentElem, rfl⟩
  have hsemiL : IsSemiPlusFredholm P := isSemiPlusFredholm_iff_isFredholmLeftIdeal_span.mpr hfredL
  have hweakL : IsWeakPlusFredholm P := ((cstar_weakPlusFredholm_tfae P).out 2 1 rfl rfl).mp hsemiL
  have hweakR : IsWeakMinusFredholm P := by
    rw [isWeakMinusFredholm_iff, xiR_eq_xiL_star, hP_proj.isSelfAdjoint.star_eq]
    exact hweakL
  have hweak : IsWeakFredholm P := ⟨hweakL, hweakR⟩
  have hfred : IsFredholmElem P := (cstar_isWeakFredholm_iff_isFredholmElem P).mp hweak
  have h13P := (cstar_weakPlusFredholm_delta_tfae P).out 1 3 rfl rfl
  have hdelta : delta (Ideal.span {P} : Ideal B) < ⊤ := (h13P.mp hweakL).1
  exact ⟨hsoc_ne_top, P, hP_ne, hP_not_unit, hspan_gt_bot, hspan_lt_top, hxiP, hweak, hfred,
    hdelta⟩

end NonVacuity

end

end Papers.arxiv_2404_09224
