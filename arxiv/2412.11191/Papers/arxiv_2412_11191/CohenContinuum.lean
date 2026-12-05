module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenCardinalPreservation
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.GenericExtension
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingPreservation

/-!
# Cardinals and Continuum in the Cohen Model

This module establishes the cardinal and continuum arithmetic of the Cohen forcing extension
$N = M[G]$ obtained from a transitive model $M \models \mathrm{ZFC} + \mathsf{CH}$ by forcing
with $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$ (Section 2.5, "The Cohen model", of Damian
Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin
algebra*, `arXiv:2412.11191`), under standard Lean axioms:

- `cohenModel_cardinals_and_continuum`: $N = M[G]$ is a transitive $\mathrm{ZFC}$-model class
  satisfying $(\omega_1)^N = (\omega_1)^M$, $(\omega_2)^N = (\omega_2)^M$, and
  $(2^{\aleph_0})^N = (\omega_2)^N$.
-/

public section
open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal
namespace Papers.arxiv_2412_11191
section CohenContinuum
universe u

private lemma omegaOne_subset_omegaTwo {M : ZFClass.{u}} (h : M.modelOmegaOne ≤ M.modelOmegaTwo) :
    M.modelOmegaOne.toZFSet ⊆ M.modelOmegaTwo.toZFSet := fun u hu ↦ by
  obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le h)

/-- The set of nice `ℙ`-names for subsets of `ω` in `M`. -/
private noncomputable def niceOmegaSet (M : ZFClass.{u}) : ZFSet.{u} :=
  (M.powersetIn (Ordinal.omega0.toZFSet.prod (cohenPSet M))).sep fun σ ↦
    ∀ n ∈ Ordinal.omega0.toZFSet, ∀ p q : ZFSet.{u},
      ZFSet.pair n p ∈ σ → ZFSet.pair n q ∈ σ → p ≠ q →
      ¬ ∃ r ∈ cohenPSet M, ZFSet.pair r p ∈ cohenLeSet M ∧ ZFSet.pair r q ∈ cohenLeSet M

private lemma isDef_pairPairMem {N : ZFClass.{u}} (htrN : N.IsTransitiveClass)
    (hrudN : N.IsRudimentaryClosed) {π : ZFSet.{u}} (hπN : π ∈ N) :
    N.StDef 3 (fun zs ↦ ZFSet.pair (ZFSet.pair (zs 0).1 (zs 1).1) (zs 2).1 ∈ π) :=
  StDef.congr (fun zs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hrudN.pair_mem (zs 0).2 (zs 1).2⟩, rfl, h⟩,
      fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
  StDef.ex (((isDef_isPair htrN).relabel (![1, 2, 0] : Fin 3 → Fin 4)).and
    (stDef_pairMem_const htrN ⟨π, hπN⟩ 0 3))
private lemma isDef_pairConstMem {N : ZFClass.{u}} (htr : N.IsTransitiveClass)
    {c : ZFSet.{u}} (hc : c ∈ N) :
    N.StDef 2 (fun xs ↦ ZFSet.pair (xs 0).1 c ∈ (xs 1).1) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
    (((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix ⟨c, hc⟩)
private lemma isDef_cohenRealWitness {N : ZFClass.{u}} (htrN : N.IsTransitiveClass)
    (hrudN : N.IsRudimentaryClosed) {gSet ω₂ πProd : ZFSet.{u}}
    (hgSetN : gSet ∈ N) (hω2N : ω₂ ∈ N) (hπProdN : πProd ∈ N) :
    N.StDef 2 (fun ys ↦ ∃ p : N, p.1 ∈ gSet ∧
      ∃ β : N, β.1 ∈ ω₂ ∧
        ZFSet.pair (ZFSet.pair (ys 1).1 (ys 0).1) β.1 ∈ πProd ∧
        ZFSet.pair β.1 (boolToZF true) ∈ p.1) :=
  StDef.congr (fun ys ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
  StDef.ex ((StDef.of_mem_const 0 ⟨gSet, hgSetN⟩).and <|
    StDef.ex ((StDef.of_mem_const 0 ⟨ω₂, hω2N⟩).and <|
      ((isDef_pairPairMem htrN hrudN hπProdN).relabel (![3, 2, 0] : Fin 3 → Fin 4)).and
      ((isDef_pairConstMem (N := N) htrN (c := boolToZF true)
        (hrudN.singleton_mem hrudN.empty_mem)).relabel (![0, 1] : Fin 2 → Fin 4))))
/-- In `N = M[G]`, `(ω₂)^M` injects into `P^N(ω)` via the `(ω₂)^M` Cohen reals added by `G`. -/
private theorem exists_inj_omegaTwo_powersetOmega_in_genericExtension {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G) :
    let N := M.genericExtension G
    ∃ ι₁ ∈ N, ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet
      (N.powersetIn Ordinal.omega0.toZFSet) ι₁ := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem; have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1; have hω1M := hω1Card.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1; have hω2M := hω2Card.1
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  have hP := isZFForcingPoset_cohen hZF hω2M; let N := M.genericExtension G
  have hN : N.IsZFCModel :=
    ZFClass.isZFCModel_genericExtension_of_generic hM hP hPM hLeM hrud.empty_mem hG
  have hZFN := hN.isZFModel; have htrN := hZFN.isTransitiveClass
  have hrudN := hZFN.isRudimentaryClosed; have hcompN := hZFN.satisfiesComprehension
  have hsubMN : M ⊆ N := stSubs_genericExtension hZF hrud.empty_mem hG.2.1
  let PωN := N.powersetIn Ordinal.omega0.toZFSet
  have hωN : Ordinal.omega0.toZFSet ∈ N := hZFN.stOmg0_toZFSet_mem
  have hPωNM : PωN ∈ N := hZFN.powersetIn_mem hωN
  obtain ⟨πProd, hπProdM, hπProd⟩ :=
    hZF.stExst_isZFInjection_prod_self (hωSpec.1.le.trans hω2Spec.1.le) hω2Card
  obtain ⟨gSet, hgSetN, hgSetIff⟩ :=
    gSet_mem_genericExtension hZF hPM hrud.empty_mem hG
  let ι₁ := (M.modelOmegaTwo.toZFSet.prod PωN).sep fun z ↦
    ∃ α x : N, α.1 ∈ M.modelOmegaTwo.toZFSet ∧ z = ZFSet.pair α.1 x.1 ∧
      x.1 = Ordinal.omega0.toZFSet.sep fun n ↦
        ∃ p ∈ gSet, ∃ β ∈ M.modelOmegaTwo.toZFSet,
          ZFSet.pair (ZFSet.pair α.1 n) β ∈ πProd ∧
          ZFSet.pair β (boolToZF true) ∈ p
  have hι₁N : ι₁ ∈ N := by
    have hMemR := isDef_cohenRealWitness htrN hrudN hgSetN (hsubMN hω2M) (hsubMN hπProdM)
    have hXEq : N.StDef 2 (fun ys ↦ (ys 0).1 = Ordinal.omega0.toZFSet.sep fun n ↦
        ∃ p ∈ gSet, ∃ β ∈ M.modelOmegaTwo.toZFSet,
          ZFSet.pair (ZFSet.pair (ys 1).1 n) β ∈ πProd ∧
          ZFSet.pair β (boolToZF true) ∈ p) :=
      StDef.congr (fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n hn ⟨_, ⟨p, hpG, β, hβ, hπ, hp⟩⟩ ↦ by
            rw [h]; exact ZFSet.mem_sep.mpr ⟨hn, p.1, hpG, β.1, hβ, hπ, hp⟩⟩,
          fun ⟨h1, h2⟩ ↦ ZFSet.ext fun n ↦ ⟨fun hn ↦ ?_,
            fun hn ↦ by
              obtain ⟨hnω, p, hpG, β, hβ, hπ, hp⟩ := ZFSet.mem_sep.mp hn
              exact h2 ⟨n, htrN.mem_of_mem hωN hnω⟩ hnω
                ⟨hnω, ⟨p, htrN.mem_of_mem hgSetN hpG⟩, hpG,
                 ⟨β, htrN.mem_of_mem (hsubMN hω2M) hβ⟩, hβ, hπ, hp⟩⟩⟩
        · obtain ⟨hnω, p, hpG, β, hβ, hπ, hp⟩ := ZFSet.mem_sep.mp (h ▸ hn)
          exact ⟨hnω, ⟨p, htrN.mem_of_mem hgSetN hpG⟩, hpG,
            ⟨β, htrN.mem_of_mem (hsubMN hω2M) hβ⟩, hβ, hπ, hp⟩
        · obtain ⟨hnω, p, hpG, β, hβ, hπ, hp⟩ := h1 ⟨n, htrN.mem_of_mem (ys 0).2 hn⟩ hn
          exact ZFSet.mem_sep.mpr ⟨hnω, p.1, hpG, β.1, hβ, hπ, hp⟩) <|
      (StDef.all ((StDef.of_mem 0 1).imp ((StDef.of_mem_const 0 ⟨_, hωN⟩).and
        (hMemR.relabel (![0, 2] : Fin 2 → Fin 3))))).and
      (StDef.all ((StDef.of_mem_const 0 ⟨_, hωN⟩).imp
        (((StDef.of_mem_const 0 ⟨_, hωN⟩).and (hMemR.relabel (![0, 2] : Fin 2 → Fin 3))).imp
          (StDef.of_mem 0 1))))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <|
        (StDef.of_mem_const 1 ⟨_, hsubMN hω2M⟩).and <|
        ((isDef_isPair htrN).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        (hXEq.relabel (![0, 1] : Fin 2 → Fin 3)))).sep_mem
      htrN hcompN (hrudN.prod_mem (hsubMN hω2M) hPωNM)
  have hι₁Inj : ZFSet.IsZFInjection M.modelOmegaTwo.toZFSet PωN ι₁ := by
    refine ⟨⟨ZFSet.sep_subset, fun α hα ↦ ?_⟩, fun α₁ hα₁ α₂ hα₂ x h1 h2 ↦ ?_⟩
    · let rα := Ordinal.omega0.toZFSet.sep fun n ↦
        ∃ p ∈ gSet, ∃ β ∈ M.modelOmegaTwo.toZFSet,
          ZFSet.pair (ZFSet.pair α n) β ∈ πProd ∧ ZFSet.pair β (boolToZF true) ∈ p
      have hrDef : N.StDef 1 (fun xs ↦ ∃ p : N, p.1 ∈ gSet ∧
          ∃ β : N, β.1 ∈ M.modelOmegaTwo.toZFSet ∧
            ZFSet.pair (ZFSet.pair α (xs 0).1) β.1 ∈ πProd ∧
            ZFSet.pair β.1 (boolToZF true) ∈ p.1) :=
        StDef.congr (fun _ ↦ Iff.rfl) <|
        StDef.ex ((StDef.of_mem_const 0 ⟨gSet, hgSetN⟩).and <|
          StDef.ex ((StDef.of_mem_const 0 ⟨_, hsubMN hω2M⟩).and <|
            (((isDef_pairPairMem htrN hrudN (hsubMN hπProdM)).fix
              ⟨α, htrN.mem_of_mem (hsubMN hω2M) hα⟩).relabel (![2, 0] : Fin 2 → Fin 3)).and
            ((isDef_pairConstMem (N := N) htrN (c := boolToZF true)
              (hrudN.singleton_mem hrudN.empty_mem)).relabel (![0, 1] : Fin 2 → Fin 3))))
      have hrαN : rα ∈ N := (hrDef.congr
        (P := fun xs ↦ ∃ p ∈ gSet, ∃ β ∈ M.modelOmegaTwo.toZFSet,
          ZFSet.pair (ZFSet.pair α (xs 0).1) β ∈ πProd ∧ ZFSet.pair β (boolToZF true) ∈ p)
        fun _ ↦ ⟨fun ⟨p, hpG, β, hβ, hπ, hp⟩ ↦
            ⟨⟨p, htrN.mem_of_mem hgSetN hpG⟩, hpG,
             ⟨β, htrN.mem_of_mem (hsubMN hω2M) hβ⟩, hβ, hπ, hp⟩,
          fun ⟨p, hpG, β, hβ, hπ, hp⟩ ↦ ⟨p.1, hpG, β.1, hβ, hπ, hp⟩⟩).sep_mem htrN hcompN hωN
      refine ⟨rα, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hα, mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hrαN⟩⟩,
        ⟨α, htrN.mem_of_mem (hsubMN hω2M) hα⟩, ⟨rα, hrαN⟩, hα, rfl, rfl⟩, fun x' hx' ↦ ?_⟩
      obtain ⟨_, α', x'', _, hEq, hEq'⟩ := ZFSet.mem_sep.mp hx'
      obtain ⟨eα', rx⟩ := ZFSet.pair_injective hEq
      rw [← eα'] at hEq'
      exact rx.trans hEq'
    · by_contra hne
      obtain ⟨_, α₁', x₁', _, hEq1, h1Eq⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, α₂', x₂', _, hEq2, h2Eq⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eα1, ex1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨eα2, ex2⟩ := ZFSet.pair_injective hEq2
      have hωSubΩ₂ : Ordinal.omega0.toZFSet ⊆ M.modelOmegaTwo.toZFSet := fun u hu ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans (hωSpec.1.trans hω2Spec.1))
      let D := (cohenPSet M).sep fun p ↦
        ∃ n ∈ Ordinal.omega0.toZFSet,
          ∃ β₁ ∈ M.modelOmegaTwo.toZFSet, ∃ β₂ ∈ M.modelOmegaTwo.toZFSet,
            ZFSet.pair (ZFSet.pair α₁ n) β₁ ∈ πProd ∧
            ZFSet.pair (ZFSet.pair α₂ n) β₂ ∈ πProd ∧
            ZFSet.pair β₁ (boolToZF true) ∈ p ∧
            ZFSet.pair β₂ (boolToZF false) ∈ p
      have hDM : D ∈ M := by
        have hP3 := isDef_pairPairMem htr hrud hπProdM
        exact (StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          refine ⟨fun ⟨n, hn, β₁, hβ₁, β₂, hβ₂, h1, h2, h3, h4⟩ ↦
              ⟨⟨n, htr.mem_of_mem hωM hn⟩, ⟨β₁, htr.mem_of_mem hω2M hβ₁⟩,
                ⟨β₂, htr.mem_of_mem hω2M hβ₂⟩, hn, hβ₁, hβ₂, h1, h2, h3, h4⟩,
            fun ⟨n, β₁, β₂, hn, hβ₁, hβ₂, h1, h2, h3, h4⟩ ↦
              ⟨n.1, hn, β₁.1, hβ₁, β₂.1, hβ₂, h1, h2, h3, h4⟩⟩) <|
          StDef.ex (StDef.ex (StDef.ex <|
            (StDef.of_mem_const 2 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 1 ⟨_, hω2M⟩).and <|
            (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <|
            ((hP3.fix ⟨α₁, htr.mem_of_mem hω2M hα₁⟩).relabel (![2, 1] : Fin 2 → Fin 4)).and <|
            ((hP3.fix ⟨α₂, htr.mem_of_mem hω2M hα₂⟩).relabel (![2, 0] : Fin 2 → Fin 4)).and <|
            ((isDef_pairConstMem (N := M) htr (c := boolToZF true)
              (hrud.singleton_mem hrud.empty_mem)).relabel (![1, 3] : Fin 2 → Fin 4)).and
            ((isDef_pairConstMem (N := M) htr (c := boolToZF false) hrud.empty_mem).relabel
              (![0, 3] : Fin 2 → Fin 4))))).sep_mem
          htr hcomp hPM
      obtain ⟨p, hpG, hpD, _⟩ := hG.exists_dense_below hZF hP hPM hLeM hDM ZFSet.sep_subset
        hG.2.1 fun q hq _ ↦ by
          obtain ⟨q₀, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp hq
          have hexN : ∃ n ∈ Ordinal.omega0.toZFSet,
              ∀ β₁ β₂ : ZFSet.{u},
                (h1π : ZFSet.pair (ZFSet.pair α₁ n) β₁ ∈ πProd) →
                (h2π : ZFSet.pair (ZFSet.pair α₂ n) β₂ ∈ πProd) →
                (⟨β₁, (ZFSet.pair_mem_prod.mp (hπProd.1.1 h1π)).2⟩ : OmegaTwoIdx M) ∉ q₀.dom ∧
                (⟨β₂, (ZFSet.pair_mem_prod.mp (hπProd.1.1 h2π)).2⟩ : OmegaTwoIdx M) ∉ q₀.dom := by
            by_contra hnone
            have hsubN : Ordinal.omega0.toZFSet ⊆ ZFSet.iUnion fun x : q₀.dom ↦
                ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u}, ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                  ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet := by
              intro n hn
              obtain ⟨β₁, h1π, _⟩ := hπProd.1.2 (ZFSet.pair α₁ n)
                (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn⟩)
              obtain ⟨β₂, h2π, _⟩ := hπProd.1.2 (ZFSet.pair α₂ n)
                (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn⟩)
              have hβ₁ω2 := (ZFSet.pair_mem_prod.mp (hπProd.1.1 h1π)).2
              have hβ₂ω2 := (ZFSet.pair_mem_prod.mp (hπProd.1.1 h2π)).2
              by_cases h1d : (⟨β₁, hβ₁ω2⟩ : OmegaTwoIdx M) ∈ q₀.dom
              · exact ZFSet.mem_iUnion.mpr ⟨⟨⟨β₁, hβ₁ω2⟩, h1d⟩,
                  ZFSet.mem_sep.mpr ⟨hn, β₁, .inl h1π⟩⟩
              · have h2d : (⟨β₂, hβ₂ω2⟩ : OmegaTwoIdx M) ∈ q₀.dom := by
                  by_contra h2n
                  exact hnone ⟨n, hn, fun β₁' β₂' h1π' h2π' ↦ by
                    have e1 : β₁' = β₁ := (hπProd.1.2 (ZFSet.pair α₁ n)
                      (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn⟩)).unique h1π' h1π
                    have e2 : β₂' = β₂ := (hπProd.1.2 (ZFSet.pair α₂ n)
                      (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn⟩)).unique h2π' h2π
                    subst e1 e2; exact ⟨h1d, h2n⟩⟩
                exact ZFSet.mem_iUnion.mpr ⟨⟨⟨β₂, hβ₂ω2⟩, h2d⟩,
                  ZFSet.mem_sep.mpr ⟨hn, β₂, .inr h2π⟩⟩
            have hfinFiber : ∀ x : q₀.dom,
                (ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u}, ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                  ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet).card ≤ 2 := by
              intro x
              let Sx := ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u},
                ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet
              have hle2 : ∀ n₁ ∈ Sx, ∀ n₂ ∈ Sx, ∀ n₃ ∈ Sx, n₁ = n₂ ∨ n₁ = n₃ ∨ n₂ = n₃ := by
                intro n₁ hn1 n₂ hn2 n₃ hn3
                obtain ⟨hn1ω, _, h1c⟩ := ZFSet.mem_sep.mp hn1
                obtain ⟨hn2ω, _, h2c⟩ := ZFSet.mem_sep.mp hn2
                obtain ⟨hn3ω, _, h3c⟩ := ZFSet.mem_sep.mp hn3
                rcases h1c with h1a | h1b <;>
                  rcases h2c with h2a | h2b <;> rcases h3c with h3a | h3b
                · left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn2ω⟩) x.1.1 h1a h2a)).2
                · left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn2ω⟩) x.1.1 h1a h2a)).2
                · right; left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn3ω⟩) x.1.1 h1a h3a)).2
                · right; right; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn2ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn3ω⟩) x.1.1 h2b h3b)).2
                · right; right; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn2ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn3ω⟩) x.1.1 h2a h3a)).2
                · right; left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn3ω⟩) x.1.1 h1b h3b)).2
                · left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn2ω⟩) x.1.1 h1b h2b)).2
                · left; exact (ZFSet.pair_injective (hπProd.2 _
                    (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn1ω⟩)
                    _ (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn2ω⟩) x.1.1 h1b h2b)).2
              by_cases he : ∃ n₁, n₁ ∈ Sx
              · obtain ⟨n₁, hn1⟩ := he
                by_cases he2 : ∃ n₂ ∈ Sx, n₂ ≠ n₁
                · obtain ⟨n₂, hn2, hne21⟩ := he2
                  have hsub2 : Sx ⊆ insert n₁ (insert n₂ (∅ : ZFSet.{u})) := fun n hn ↦ by
                    rcases hle2 n hn n₁ hn1 n₂ hn2 with rfl | rfl | hEq
                    · exact ZFSet.mem_insert_iff.mpr (.inl rfl)
                    · exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl)))
                    · exact (hne21 hEq.symm).elim
                  have hc1 : ∀ a (s : ZFSet.{u}), (insert a s).card ≤ s.card + 1 := fun a s ↦ by
                    by_cases h : a ∈ s
                    · have : insert a s = s := ZFSet.ext fun u ↦
                        ⟨fun hu ↦ (ZFSet.mem_insert_iff.mp hu).elim (· ▸ h) id,
                         fun hu ↦ ZFSet.mem_insert_iff.mpr (.inr hu)⟩
                      rw [this]; exact le_self_add
                    · rw [ZFSet.card_insert_of_notMem h]
                  refine (ZFSet.card_le_of_subset hsub2).trans ?_
                  calc (insert n₁ (insert n₂ (∅ : ZFSet.{u}))).card
                      ≤ (insert n₂ (∅ : ZFSet.{u})).card + 1 := hc1 _ _
                    _ ≤ (∅ : ZFSet.{u}).card + 1 + 1 := add_le_add_left (hc1 _ _) 1
                    _ = 2 := by rw [ZFSet.card_empty]; norm_num
                · have hsub1 : Sx ⊆ insert n₁ ∅ := fun n hn ↦ by
                    by_contra hnot
                    exact he2 ⟨n, hn, fun hEq ↦ hnot (ZFSet.mem_insert_iff.mpr (.inl hEq))⟩
                  refine (ZFSet.card_le_of_subset hsub1).trans ?_
                  rw [ZFSet.card_insert_of_notMem (ZFSet.notMem_empty n₁), ZFSet.card_empty]
                  norm_num
              · have hsub0 : Sx = ∅ := ZFSet.ext fun n ↦
                  ⟨fun hn ↦ (he ⟨n, hn⟩).elim, fun hn ↦ (ZFSet.notMem_empty n hn).elim⟩
                change Sx.card ≤ 2
                rw [hsub0, ZFSet.card_empty]; norm_num
            have hωFin : Ordinal.omega0.toZFSet.card < ℵ₀ := by
              refine (ZFSet.card_le_of_subset hsubN).trans_lt ?_
              apply Cardinal.lift_lt.{u, u + 1}.mp
              rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
              have hsurj : Function.Surjective
                  (fun p : Σ x : q₀.dom, ↥(ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u},
                      ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                      ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet) ↦
                    (⟨p.2.1, ZFSet.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ :
                      ↥(ZFSet.iUnion fun x : q₀.dom ↦ ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u},
                        ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                        ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet))) := by
                rintro ⟨n, hn⟩
                obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.mp hn
                exact ⟨⟨x, ⟨n, hx⟩⟩, rfl⟩
              have hfinFib : ∀ x : q₀.dom, Finite ↥(ZFSet.sep (fun n ↦ ∃ b : ZFSet.{u},
                  ZFSet.pair (ZFSet.pair α₁ n) x.1.1 ∈ πProd ∨
                  ZFSet.pair (ZFSet.pair α₂ n) x.1.1 ∈ πProd) Ordinal.omega0.toZFSet) := fun x ↦ by
                rw [← Cardinal.lt_aleph0_iff_finite, ZFSet.cardinalMk_coe_sort,
                  ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_lt]
                exact (hfinFiber x).trans_lt (by norm_num : (2 : Cardinal.{u}) < ℵ₀)
              exact (Cardinal.mk_le_of_surjective hsurj).trans_lt
                (@Cardinal.mk_lt_aleph0 _ (@Finite.instSigma _ _ inferInstance hfinFib))
            rw [Ordinal.card_toZFSet, Ordinal.card_omega0] at hωFin
            exact (lt_irrefl _ hωFin).elim
          obtain ⟨n, hn, hnFresh⟩ := hexN
          obtain ⟨β₁, h1π, _⟩ :=
            hπProd.1.2 (ZFSet.pair α₁ n) (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn⟩)
          obtain ⟨β₂, h2π, _⟩ :=
            hπProd.1.2 (ZFSet.pair α₂ n) (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn⟩)
          have hβ₁ω2 := (ZFSet.pair_mem_prod.mp (hπProd.1.1 h1π)).2
          have hβ₂ω2 := (ZFSet.pair_mem_prod.mp (hπProd.1.1 h2π)).2
          obtain ⟨hd1, hd2⟩ := hnFresh β₁ β₂ h1π h2π
          have hβne : (⟨β₁, hβ₁ω2⟩ : OmegaTwoIdx M) ≠ ⟨β₂, hβ₂ω2⟩ := fun hEq ↦ by
            have hbEq : β₁ = β₂ := congrArg Subtype.val hEq
            have hpEq := hπProd.2 _ (ZFSet.pair_mem_prod.mpr ⟨hα₁, hωSubΩ₂ hn⟩)
              _ (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hn⟩) β₁ h1π (hbEq ▸ h2π)
            exact hne (ZFSet.pair_injective hpEq).1
          let r : CohenCond (OmegaTwoIdx M) :=
            { graph := insert (⟨β₁, hβ₁ω2⟩, true) (insert (⟨β₂, hβ₂ω2⟩, false) q₀.graph)
              singleVal := by
                intro a ha b hb hab
                rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
                rcases Finset.mem_insert.mp hb with rfl | hb1
                · rfl
                · rcases Finset.mem_insert.mp hb1 with rfl | hb2
                  · exact (hβne hab).elim
                  · exact (hd1 (CohenCond.mem_dom_iff.mpr ⟨b.2, by
                      rw [show (⟨β₁, hβ₁ω2⟩ : OmegaTwoIdx M) = b.1 from hab]; exact hb2⟩)).elim
                · rcases Finset.mem_insert.mp ha1 with rfl | ha2
                  · exact (hβne hab.symm).elim
                  · exact (hd1 (CohenCond.mem_dom_iff.mpr ⟨a.2, by
                      rw [show (⟨β₁, hβ₁ω2⟩ : OmegaTwoIdx M) = a.1 from hab.symm]; exact ha2⟩)).elim
                · rcases Finset.mem_insert.mp ha1 with rfl | ha2 <;>
                  rcases Finset.mem_insert.mp hb1 with rfl | hb2
                  · rfl
                  · exact (hd2 (CohenCond.mem_dom_iff.mpr ⟨b.2, by
                      rw [show (⟨β₂, hβ₂ω2⟩ : OmegaTwoIdx M) = b.1 from hab]; exact hb2⟩)).elim
                  · exact (hd2 (CohenCond.mem_dom_iff.mpr ⟨a.2, by
                      rw [show (⟨β₂, hβ₂ω2⟩ : OmegaTwoIdx M) = a.1 from hab.symm]; exact ha2⟩)).elim
                  · exact q₀.singleVal a ha2 b hb2 hab }
          refine ⟨r.toZFSet, ZFSet.mem_sep.mpr ⟨(mem_cohenPSet_iff hZF hω2M).mpr ⟨r, rfl⟩,
            n, hn, β₁, hβ₁ω2, β₂, hβ₂ω2, h1π, h2π,
            CohenCond.mem_toZFSet_iff.mpr ⟨(⟨β₁, hβ₁ω2⟩, true), Finset.mem_insert_self _ _, rfl⟩,
            CohenCond.mem_toZFSet_iff.mpr ⟨(⟨β₂, hβ₂ω2⟩, false),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩⟩,
            (pair_mem_cohenLeSet_iff hZF hω2M).mpr ⟨r, q₀, rfl, rfl, fun z hz ↦
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)⟩⟩
      obtain ⟨_, n, hnω, β₁, hβ₁ω2, β₂, hβ₂ω2, h1π, h2π, hp1, hp2⟩ := ZFSet.mem_sep.mp hpD
      have hnIn1 : n ∈ x := by
        rw [ex1, h1Eq, ← eα1]
        exact ZFSet.mem_sep.mpr ⟨hnω, p, (hgSetIff p).mpr hpG, β₁, hβ₁ω2, h1π, hp1⟩
      rw [ex2, h2Eq, ← eα2] at hnIn1
      obtain ⟨_, p', hp'G, β₂', hβ₂'ω2, h2π', hp'2⟩ := ZFSet.mem_sep.mp hnIn1
      have hβEq := (hπProd.1.2 (ZFSet.pair α₂ n)
        (ZFSet.pair_mem_prod.mpr ⟨hα₂, hωSubΩ₂ hnω⟩)).unique h2π' h2π
      obtain ⟨r, hrG, hrp, hrp'⟩ := hG.2.2.2.1 p hpG p' ((hgSetIff p').mp hp'G)
      obtain ⟨r₀, p₀, hrEq, hp₀Eq, hrp₀⟩ := (pair_mem_cohenLeSet_iff hZF hω2M).mp hrp
      obtain ⟨r₀', p₀', hrEq', hp₀'Eq, hrp₀'⟩ := (pair_mem_cohenLeSet_iff hZF hω2M).mp hrp'
      have hsub1 : p ⊆ r := fun q hq ↦ by
        obtain ⟨x, hx, rfl⟩ := CohenCond.mem_toZFSet_iff.mp (hp₀Eq ▸ hq)
        exact hrEq ▸ CohenCond.mem_toZFSet_iff.mpr ⟨x, hrp₀ hx, rfl⟩
      have hsub2 : p' ⊆ r := fun q hq ↦ by
        obtain ⟨x, hx, rfl⟩ := CohenCond.mem_toZFSet_iff.mp (hp₀'Eq ▸ hq)
        exact hrEq' ▸ CohenCond.mem_toZFSet_iff.mpr ⟨x, hrp₀' hx, rfl⟩
      obtain ⟨rq, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp (hG.1 r hrG)
      obtain ⟨x1, hx1, hp1Eq⟩ := CohenCond.mem_toZFSet_iff.mp (hsub1 hp2)
      obtain ⟨x2, hx2, hp2Eq⟩ := CohenCond.mem_toZFSet_iff.mp (hsub2 (hβEq ▸ hp'2))
      obtain ⟨hb1, hc1⟩ := ZFSet.pair_injective hp1Eq
      obtain ⟨hb2, hc2⟩ := ZFSet.pair_injective hp2Eq
      have hvalEq := rq.singleVal x1 hx1 x2 hx2 (Subtype.ext (hb1.symm.trans hb2))
      have hboolEq : (false : Bool) = true :=
        boolToZF_injective (hc1.trans ((congrArg boolToZF hvalEq).trans hc2.symm))
      exact Bool.false_ne_true hboolEq
  exact ⟨ι₁, hι₁N, hι₁Inj⟩

private lemma modelOmegaTwo_card_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.IsInnerModelCardinal M.modelOmegaOne ∧ M.modelOmegaOne.toZFSet ∈ M ∧
    M.IsInnerModelCardinal M.modelOmegaTwo ∧ M.modelOmegaTwo.toZFSet ∈ M :=
  ⟨hZF.modelOmegaOne_spec.2.1, hZF.modelOmegaOne_spec.2.1.1,
   (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1,
   (hZF.stInnrModelOrdSucc_spc hZF.modelOmegaOne_spec.2.1.1).2.1.1⟩

/-- Under `CH` in `M`, `(ω₂^M)^ω` injects inside `M` into `ω₂^M`. -/
private theorem exists_inj_funcSpaceOmegaOmegaTwo_omegaTwo_under_ch {M : ZFClass.{u}}
    (hM : M.IsZFCModel) (hCH : M.HasModelContinuumEq M.modelOmegaOne) :
    ∃ encF ∈ M,
      ZFSet.IsZFInjection (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet)
        M.modelOmegaTwo.toZFSet encF := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem; have hωSpec := hZF.modelOmegaOne_spec
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem hZF
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  obtain ⟨_, eCH0, heCH0M, heCH0⟩ := hCH
  let PωM := M.powersetIn Ordinal.omega0.toZFSet
  have hPωMM : PωM ∈ M := hZF.powersetIn_mem hωM
  have heCHEq : eCH0 = PωM :=
    ZFSet.ext fun z ↦ (heCH0.1 z).trans (and_comm.trans mem_powersetIn_iff.symm)
  obtain ⟨_, _, eCHBij, heCHBijM, heCHBij⟩ := heCHEq ▸ heCH0.2
  let eCH := eCHBij
  have heCHM : eCH ∈ M := heCHBijM
  have heCH : ZFSet.IsZFInjection PωM M.modelOmegaOne.toZFSet eCH := heCHBij.isZFInjection
  have hω1Leω2 : M.modelOmegaOne ≤ M.modelOmegaTwo := hω2Spec.1.le
  obtain ⟨π1, hπ1M, hπ1⟩ := hZF.stExst_isZFInjection_prod_self hωSpec.1.le hω1Card
  obtain ⟨π2, hπ2M, hπ2⟩ :=
    hZF.stExst_isZFInjection_prod_self (hωSpec.1.le.trans hω1Leω2) hω2Card
  let FωΩ₂ := M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet
  have hFωΩ₂M : FωΩ₂ ∈ M := hZF.funcSpaceIn_mem hωM hω2M
  let FωΩ₁ := M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet
  have hFωΩ₁M : FωΩ₁ ∈ M := hZF.funcSpaceIn_mem hωM hω1M
  have hω0Card : M.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωM)
  obtain ⟨π0, hπ0M, hπ0⟩ := hZF.stExst_isZFInjection_prod_self le_rfl hω0Card
  -- Under `CH`, `FωΩ₁` injects in `M` into `ω₁^M`.
  let Rβ := (M.modelOmegaOne.toZFSet.prod
      (M.powersetIn (M.modelOmegaOne.toZFSet.prod Ordinal.omega0.toZFSet))).sep
    fun z ↦ ∃ β i : M, β.1 ∈ M.modelOmegaOne.toZFSet ∧ z = ZFSet.pair β.1 i.1 ∧
      ZFSet.IsZFInjection β.1 Ordinal.omega0.toZFSet i.1
  have hRβM : Rβ ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <|
        (StDef.of_mem_const 1 ⟨_, hω1M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        ((((isDef_isInj htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix ⟨_, hωM⟩).relabel
          (![1, 0] : Fin 2 → Fin 3)))).sep_mem
      htr hcomp (hrud.prod_mem hω1M (hZF.powersetIn_mem (hrud.prod_mem hω1M hωM)))
  have hRβTot : ∀ β ∈ M.modelOmegaOne.toZFSet,
      ∃ i ∈ M.powersetIn (M.modelOmegaOne.toZFSet.prod Ordinal.omega0.toZFSet),
        ZFSet.pair β i ∈ Rβ := fun β hβ ↦ by
    obtain ⟨γ, hγω1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    have hγM : γ.toZFSet ∈ M := htr.mem_of_mem hω1M hβ
    obtain ⟨θ, hθγ, hθCard, e₀, he₀M, he₀⟩ := hZF.exists_isInnerModelCardinal_bij_ord hγM
    have hθω : θ ≤ Ordinal.omega0 := by
      by_contra hlt
      push Not at hlt
      exact not_le_of_gt (hθγ.trans_lt hγω1) (hωSpec.2.2 θ hlt hθCard)
    let eInv := ZFSet.funcInv γ.toZFSet θ.toZFSet e₀
    have heInvM : eInv ∈ M := hZF.funcInv_mem hθCard.1 hγM he₀M
    have heInv := ZFSet.isZFBijection_funcInv he₀
    let i := (γ.toZFSet.prod Ordinal.omega0.toZFSet).sep fun q ↦ q ∈ eInv
    have hiM : i ∈ M :=
      (StDef.of_mem_const 0 ⟨eInv, heInvM⟩).sep_mem htr hcomp (hrud.prod_mem hγM hωM)
    have hiInj : ZFSet.IsZFInjection γ.toZFSet Ordinal.omega0.toZFSet i := by
      have hθSub : θ.toZFSet ⊆ Ordinal.omega0.toZFSet := fun u hu ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hθω)
      refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
        heInv.2.1 a₁ ha₁ a₂ ha₂ b (ZFSet.mem_sep.mp h1).2 (ZFSet.mem_sep.mp h2).2⟩
      obtain ⟨b, hab, huniq⟩ := heInv.1.2 a ha
      have hbω := hθSub (ZFSet.pair_mem_prod.mp (heInv.1.1 hab)).2
      refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hbω⟩, hab⟩,
        fun c hc ↦ huniq c (ZFSet.mem_sep.mp hc).2⟩
    have hiSub : i ⊆ M.modelOmegaOne.toZFSet.prod Ordinal.omega0.toZFSet := fun q hq ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hq).1
      exact ZFSet.pair_mem_prod.mpr
        ⟨(ZFSet.isOrdinal_toZFSet M.modelOmegaOne).isTransitive.mem_trans ha hβ, hb⟩
    exact ⟨i, mem_powersetIn_iff.mpr ⟨hiSub, hiM⟩, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hβ, mem_powersetIn_iff.mpr ⟨hiSub, hiM⟩⟩,
        ⟨γ.toZFSet, hγM⟩, ⟨i, hiM⟩, hβ, rfl, hiInj⟩⟩
  obtain ⟨sel1, hsel1M, hsel1F, hsel1R⟩ :=
    hM.exists_choice_func hω1M (hZF.powersetIn_mem (hrud.prod_mem hω1M hωM)) hRβM hRβTot
  let enc1 := (FωΩ₁.prod M.modelOmegaOne.toZFSet).sep fun z ↦
    ∃ f β i s c w : M, f.1 ∈ FωΩ₁ ∧ β.1 ∈ M.modelOmegaOne.toZFSet ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet β.1 f.1 ∧
      (∀ β' : M, β'.1 ∈ β.1 → ¬ ZFSet.IsFunc Ordinal.omega0.toZFSet β'.1 f.1) ∧
      ZFSet.pair β.1 i.1 ∈ sel1 ∧
      (∀ u : M, u.1 ∈ s.1 ↔ ∃ n a b : M,
        ZFSet.pair n.1 a.1 ∈ f.1 ∧ ZFSet.pair a.1 b.1 ∈ i.1 ∧
        ZFSet.pair (ZFSet.pair n.1 b.1) u.1 ∈ π0) ∧
      ZFSet.pair s.1 c.1 ∈ eCH ∧ ZFSet.pair (ZFSet.pair β.1 c.1) w.1 ∈ π1 ∧
      z = ZFSet.pair f.1 w.1
  have henc1M : enc1 ∈ M := by
    have hIsFω : M.StDef 2 (fun xs ↦ ZFSet.IsFunc Ordinal.omega0.toZFSet (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        ((isDef_isFunc htr).fix ⟨_, hωM⟩)
    have hP3_0 := isDef_pairPairMem htr hrud hπ0M
    have hP3_1 := isDef_pairPairMem htr hrud hπ1M
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 5 ⟨FωΩ₁, hFωΩ₁M⟩).and <|
        (StDef.of_mem_const 4 ⟨_, hω1M⟩).and <|
        (hIsFω.relabel (![4, 5] : Fin 2 → Fin 7)).and <|
        (StDef.all ((StDef.of_mem 0 5).imp (hIsFω.relabel (![0, 6] : Fin 2 → Fin 8)).not)).and <|
        (stDef_pairMem_const htr ⟨sel1, hsel1M⟩ 4 3).and <|
        (StDef.all ((StDef.of_mem 0 3).iff (StDef.ex (StDef.ex (StDef.ex <|
          ((isDef_pairMem htr).relabel (![2, 1, 9] : Fin 3 → Fin 11)).and <|
          ((isDef_pairMem htr).relabel (![1, 0, 7] : Fin 3 → Fin 11)).and
          (hP3_0.relabel (![2, 0, 3] : Fin 3 → Fin 11))))))).and <|
        (stDef_pairMem_const htr ⟨eCH, heCHM⟩ 2 1).and <|
        (hP3_1.relabel (![4, 1, 0] : Fin 3 → Fin 7)).and
        ((isDef_isPair htr).relabel (![5, 0, 6] : Fin 3 → Fin 7)))))))).sep_mem
      htr hcomp (hrud.prod_mem hFωΩ₁M hω1M)
  have henc1Inj : ZFSet.IsZFInjection FωΩ₁ M.modelOmegaOne.toZFSet enc1 := by
    refine ⟨⟨ZFSet.sep_subset, fun f hf ↦ ?_⟩, fun f₁ _ f₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨hfM, hfFunc⟩ := mem_funcSpaceIn_iff.mp hf
      obtain ⟨β₀, hβ₀ω1, hβ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal
        hM.stInnerModelRegCardinal_modelOmegaOneCard hωSpec.1 hfM hfFunc
      let S : Set Ordinal.{u} :=
        {β : Ordinal.{u} | β < M.modelOmegaOne ∧ ZFSet.IsFunc Ordinal.omega0.toZFSet β.toZFSet f}
      have hSne : S.Nonempty := ⟨β₀, hβ₀ω1, ⟨fun q hq ↦ by
        obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hq)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hβ₀Bnd a ha b hq⟩, hfFunc.2⟩⟩
      let β := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      obtain ⟨hβω1, hfβ⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hβMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβω1
      have hmin : ∀ β' : M, β'.1 ∈ β.toZFSet → ¬ ZFSet.IsFunc Ordinal.omega0.toZFSet β'.1 f :=
        fun β' hlt hf' ↦ by
          obtain ⟨ζ, hζβ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
          exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
            ⟨hζβ.trans hβω1, hEq ▸ hf'⟩ hζβ
      obtain ⟨i, hβi, hβiU⟩ := hsel1F.2 β.toZFSet hβMem
      obtain ⟨_, β₀', i₀, _, hpEq, hiInj⟩ := ZFSet.mem_sep.mp (hsel1R _ _ hβi)
      obtain ⟨eβ0, ei0⟩ := ZFSet.pair_injective hpEq
      have hiInj' : ZFSet.IsZFInjection β.toZFSet Ordinal.omega0.toZFSet i := eβ0 ▸ ei0 ▸ hiInj
      let s := Ordinal.omega0.toZFSet.sep fun u ↦
        ∃ n a b : M, ZFSet.pair n.1 a.1 ∈ f ∧ ZFSet.pair a.1 b.1 ∈ i ∧
          ZFSet.pair (ZFSet.pair n.1 b.1) u ∈ π0
      have hsM : s ∈ M := by
        have hP3_0 := isDef_pairPairMem htr hrud hπ0M
        exact (StDef.ex (StDef.ex (StDef.ex <|
          (stDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
          (stDef_pairMem_const htr ⟨i, pair_right_mem htr (htr.mem_of_mem hsel1M hβi)⟩ 1 0).and
          (hP3_0.relabel (![2, 0, 3] : Fin 3 → Fin 4))))).sep_mem htr hcomp hωM
      have hsP : s ∈ PωM := mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hsM⟩
      obtain ⟨c, hsc, hscU⟩ := heCH.1.2 s hsP
      have hcω1 := (ZFSet.pair_mem_prod.mp (heCH.1.1 hsc)).2
      obtain ⟨w, hw, hwU⟩ := hπ1.1.2 (ZFSet.pair β.toZFSet c)
        (ZFSet.pair_mem_prod.mpr ⟨hβMem, hcω1⟩)
      have hwω1 := (ZFSet.pair_mem_prod.mp (hπ1.1.1 hw)).2
      have hsChar : ∀ u : M, u.1 ∈ s ↔ ∃ n a b : M,
          ZFSet.pair n.1 a.1 ∈ f ∧ ZFSet.pair a.1 b.1 ∈ i ∧
          ZFSet.pair (ZFSet.pair n.1 b.1) u.1 ∈ π0 := fun u ↦ by
        simp only [s, ZFSet.mem_sep]
        exact ⟨And.right, fun ⟨n, a, b, hna, hab, hnbu⟩ ↦
          ⟨(ZFSet.pair_mem_prod.mp (hπ0.1.1 hnbu)).2, n, a, b, hna, hab, hnbu⟩⟩
      refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hf, hwω1⟩,
        ⟨f, hfM⟩, ⟨_, htr.mem_of_mem hω1M hβMem⟩,
        ⟨i, pair_right_mem htr (htr.mem_of_mem hsel1M hβi)⟩, ⟨s, hsM⟩,
        ⟨c, htr.mem_of_mem hω1M hcω1⟩, ⟨w, htr.mem_of_mem hω1M hwω1⟩,
        hf, hβMem, hfβ, hmin, hβi, hsChar, hsc, hw, rfl⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, f', β', i', s', c', w'', _, hβ'ω1, hf'β', hmin', hβ'i', hs'Ch, hs'c',
        hw'', hpEq'⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨ef, ew⟩ := ZFSet.pair_injective hpEq'
      obtain ⟨ζ, _, hβ'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hβ'ω1
      have hζβ : ζ = β := by
        rcases lt_trichotomy ζ β with hlt | rfl | hgt
        · exact (hmin β' (hβ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (ef ▸ hf'β')).elim
        · rfl
        · exact (hmin' ⟨_, htr.mem_of_mem hω1M hβMem⟩
            (hβ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (ef.symm ▸ hfβ)).elim
      have eβ : β'.1 = β.toZFSet := hβ'Eq.symm.trans (by rw [hζβ])
      have ei : i'.1 = i := hβiU i'.1 (eβ ▸ hβ'i')
      have es : s'.1 = s := ZFSet.ext fun u ↦ by
        by_cases huM : u ∈ M
        · refine (hs'Ch ⟨u, huM⟩).trans ?_
          rw [← ef, ei]
          exact (hsChar ⟨u, huM⟩).symm
        · exact ⟨fun h ↦ (huM (htr.mem_of_mem s'.2 h)).elim,
            fun h ↦ (huM (htr.mem_of_mem hsM h)).elim⟩
      have ec : c'.1 = c := hscU c'.1 (es ▸ hs'c')
      exact ew.trans (hwU w''.1 (eβ ▸ ec ▸ hw''))
    · obtain ⟨_, f₁', β₁, i₁, s₁, c₁, w₁, _, _, hf₁β, _, hβ₁i₁, hs₁Ch, hs₁c₁, hw₁, hp1⟩ :=
        ZFSet.mem_sep.mp h1
      obtain ⟨_, f₂', β₂, i₂, s₂, c₂, w₂, _, _, hf₂β, _, hβ₂i₂, hs₂Ch, hs₂c₂, hw₂, hp2⟩ :=
        ZFSet.mem_sep.mp h2
      obtain ⟨ef1, ew1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ef2, ew2⟩ := ZFSet.pair_injective hp2
      have hβc := hπ1.2 _ (ZFSet.pair_mem_prod.mp (hπ1.1.1 hw₁)).1
        _ (ZFSet.pair_mem_prod.mp (hπ1.1.1 hw₂)).1 w₁.1 hw₁ (ew1.symm.trans ew2 ▸ hw₂)
      obtain ⟨eβ, ec⟩ := ZFSet.pair_injective hβc
      have ei : i₁.1 = i₂.1 :=
        (hsel1F.2 β₁.1 (ZFSet.pair_mem_prod.mp (hsel1F.1 hβ₁i₁)).1).unique hβ₁i₁ (eβ ▸ hβ₂i₂)
      have es : s₁.1 = s₂.1 := heCH.2 s₁.1 (ZFSet.pair_mem_prod.mp (heCH.1.1 hs₁c₁)).1
        s₂.1 (ZFSet.pair_mem_prod.mp (heCH.1.1 hs₂c₂)).1 c₁.1 hs₁c₁ (ec ▸ hs₂c₂)
      obtain ⟨_, β₀, i₀, _, hpR, hiInj⟩ := ZFSet.mem_sep.mp (hsel1R _ _ hβ₁i₁)
      obtain ⟨eβ0, ei0⟩ := ZFSet.pair_injective hpR
      have hiInj' : ZFSet.IsZFInjection β₁.1 Ordinal.omega0.toZFSet i₁.1 := eβ0 ▸ ei0 ▸ hiInj
      rw [ef1, ef2]; apply ZFSet.ext; intro p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨n, hn, a, ha, rfl⟩ := ZFSet.mem_prod.mp (hf₁β.1 hp)
        obtain ⟨b, hab, _⟩ := hiInj'.1.2 a ha
        have hbω := (ZFSet.pair_mem_prod.mp (hiInj'.1.1 hab)).2
        obtain ⟨u, hnbu, _⟩ := hπ0.1.2 (ZFSet.pair n b) (ZFSet.pair_mem_prod.mpr ⟨hn, hbω⟩)
        have huω := (ZFSet.pair_mem_prod.mp (hπ0.1.1 hnbu)).2
        have hus1 : u ∈ s₁.1 := (hs₁Ch ⟨u, htr.mem_of_mem hωM huω⟩).mpr
          ⟨⟨n, htr.mem_of_mem hωM hn⟩, ⟨a, htr.mem_of_mem β₁.2 ha⟩,
           ⟨b, htr.mem_of_mem hωM hbω⟩, hp, hab, hnbu⟩
        obtain ⟨n', a', b', hn'a', ha'b', hn'b'u⟩ :=
          (hs₂Ch ⟨u, htr.mem_of_mem hωM huω⟩).mp (es ▸ hus1)
        obtain ⟨en, eb⟩ := ZFSet.pair_injective (hπ0.2 _ (ZFSet.pair_mem_prod.mpr ⟨hn, hbω⟩) _
          (ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hf₂β.1 hn'a')).1,
            (ZFSet.pair_mem_prod.mp (hiInj'.1.1 (ei ▸ ha'b'))).2⟩) u hnbu hn'b'u)
        exact en ▸ (hiInj'.2 a ha a'.1 (eβ ▸ (ZFSet.pair_mem_prod.mp (hf₂β.1 hn'a')).2) b hab
          (eb ▸ ei ▸ ha'b')) ▸ hn'a'
      · obtain ⟨n, hn, a, ha, rfl⟩ := ZFSet.mem_prod.mp (hf₂β.1 hp)
        obtain ⟨b, hab, _⟩ := hiInj'.1.2 a (eβ ▸ ha)
        have hbω := (ZFSet.pair_mem_prod.mp (hiInj'.1.1 hab)).2
        obtain ⟨u, hnbu, _⟩ := hπ0.1.2 (ZFSet.pair n b) (ZFSet.pair_mem_prod.mpr ⟨hn, hbω⟩)
        have huω := (ZFSet.pair_mem_prod.mp (hπ0.1.1 hnbu)).2
        have hus2 : u ∈ s₂.1 := (hs₂Ch ⟨u, htr.mem_of_mem hωM huω⟩).mpr
          ⟨⟨n, htr.mem_of_mem hωM hn⟩, ⟨a, htr.mem_of_mem β₂.2 ha⟩,
           ⟨b, htr.mem_of_mem hωM hbω⟩, hp, ei ▸ hab, hnbu⟩
        obtain ⟨n', a', b', hn'a', ha'b', hn'b'u⟩ :=
          (hs₁Ch ⟨u, htr.mem_of_mem hωM huω⟩).mp (es.symm ▸ hus2)
        obtain ⟨en, eb⟩ := ZFSet.pair_injective (hπ0.2 _ (ZFSet.pair_mem_prod.mpr ⟨hn, hbω⟩) _
          (ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hf₁β.1 hn'a')).1,
            (ZFSet.pair_mem_prod.mp (hiInj'.1.1 ha'b')).2⟩) u hnbu hn'b'u)
        exact en ▸ (hiInj'.2 a (eβ ▸ ha) a'.1 (ZFSet.pair_mem_prod.mp (hf₁β.1 hn'a')).2 b hab
          (eb ▸ ha'b')) ▸ hn'a'
  let Rγ := (M.modelOmegaTwo.toZFSet.prod
      (M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaOne.toZFSet))).sep
    fun z ↦ ∃ γ i : M, γ.1 ∈ M.modelOmegaTwo.toZFSet ∧ z = ZFSet.pair γ.1 i.1 ∧
      ZFSet.IsZFInjection γ.1 M.modelOmegaOne.toZFSet i.1
  have hRγM : Rγ ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hω2M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
        ((((isDef_isInj htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix ⟨_, hω1M⟩).relabel
          (![1, 0] : Fin 2 → Fin 3)))).sep_mem
      htr hcomp (hrud.prod_mem hω2M (hZF.powersetIn_mem (hrud.prod_mem hω2M hω1M)))
  have hRγTot : ∀ γ ∈ M.modelOmegaTwo.toZFSet,
      ∃ i ∈ M.powersetIn (M.modelOmegaTwo.toZFSet.prod M.modelOmegaOne.toZFSet),
        ZFSet.pair γ i ∈ Rγ := fun γ hγ ↦ by
    obtain ⟨δ, hδω2, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
    have hδM : δ.toZFSet ∈ M := htr.mem_of_mem hω2M hγ
    obtain ⟨θ, hθδ, hθCard, e₀, he₀M, he₀⟩ := hZF.exists_isInnerModelCardinal_bij_ord hδM
    have hθω1 : θ ≤ M.modelOmegaOne := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (hθδ.trans_lt hδω2) (hω2Spec.2.2 θ hlt hθCard)
    let eInv := ZFSet.funcInv δ.toZFSet θ.toZFSet e₀
    have heInvM : eInv ∈ M := hZF.funcInv_mem hθCard.1 hδM he₀M
    have heInv := ZFSet.isZFBijection_funcInv he₀
    let i := (δ.toZFSet.prod M.modelOmegaOne.toZFSet).sep fun q ↦ q ∈ eInv
    have hiM : i ∈ M :=
      (StDef.of_mem_const 0 ⟨eInv, heInvM⟩).sep_mem htr hcomp (hrud.prod_mem hδM hω1M)
    have hiInj : ZFSet.IsZFInjection δ.toZFSet M.modelOmegaOne.toZFSet i := by
      have hθSub : θ.toZFSet ⊆ M.modelOmegaOne.toZFSet := fun u hu ↦ by
        obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hθω1)
      refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
        heInv.2.1 a₁ ha₁ a₂ ha₂ b (ZFSet.mem_sep.mp h1).2 (ZFSet.mem_sep.mp h2).2⟩
      obtain ⟨b, hab, huniq⟩ := heInv.1.2 a ha
      have hbω1 := hθSub (ZFSet.pair_mem_prod.mp (heInv.1.1 hab)).2
      refine ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hbω1⟩, hab⟩,
        fun c hc ↦ huniq c (ZFSet.mem_sep.mp hc).2⟩
    have hiSub : i ⊆ M.modelOmegaTwo.toZFSet.prod M.modelOmegaOne.toZFSet := fun q hq ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hq).1
      exact ZFSet.pair_mem_prod.mpr
        ⟨(ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans ha hγ, hb⟩
    exact ⟨i, mem_powersetIn_iff.mpr ⟨hiSub, hiM⟩, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hγ, mem_powersetIn_iff.mpr ⟨hiSub, hiM⟩⟩,
        ⟨δ.toZFSet, hδM⟩, ⟨i, hiM⟩, hγ, rfl, hiInj⟩⟩
  obtain ⟨sel2, hsel2M, hsel2F, hsel2R⟩ :=
    hM.exists_choice_func hω2M (hZF.powersetIn_mem (hrud.prod_mem hω2M hω1M)) hRγM hRγTot
  let encF := (FωΩ₂.prod M.modelOmegaTwo.toZFSet).sep fun z ↦
    ∃ f γ i g c w : M, f.1 ∈ FωΩ₂ ∧ γ.1 ∈ M.modelOmegaTwo.toZFSet ∧
      ZFSet.IsFunc Ordinal.omega0.toZFSet γ.1 f.1 ∧
      (∀ γ' : M, γ'.1 ∈ γ.1 → ¬ ZFSet.IsFunc Ordinal.omega0.toZFSet γ'.1 f.1) ∧
      ZFSet.pair γ.1 i.1 ∈ sel2 ∧ g.1 ∈ FωΩ₁ ∧
      (∀ n b : M, ZFSet.pair n.1 b.1 ∈ g.1 ↔
        ∃ a : M, ZFSet.pair n.1 a.1 ∈ f.1 ∧ ZFSet.pair a.1 b.1 ∈ i.1) ∧
      ZFSet.pair g.1 c.1 ∈ enc1 ∧ ZFSet.pair (ZFSet.pair γ.1 c.1) w.1 ∈ π2 ∧
      z = ZFSet.pair f.1 w.1
  have hencFM : encF ∈ M := by
    have hIsFω : M.StDef 2 (fun xs ↦ ZFSet.IsFunc Ordinal.omega0.toZFSet (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        ((isDef_isFunc htr).fix ⟨_, hωM⟩)
    have hP3_2 := isDef_pairPairMem htr hrud hπ2M
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 5 ⟨FωΩ₂, hFωΩ₂M⟩).and <|
        (StDef.of_mem_const 4 ⟨_, hω2M⟩).and <|
        (hIsFω.relabel (![4, 5] : Fin 2 → Fin 7)).and <|
        (StDef.all ((StDef.of_mem 0 5).imp (hIsFω.relabel (![0, 6] : Fin 2 → Fin 8)).not)).and <|
        (stDef_pairMem_const htr ⟨sel2, hsel2M⟩ 4 3).and <|
        (StDef.of_mem_const 2 ⟨FωΩ₁, hFωΩ₁M⟩).and <|
        (StDef.all (StDef.all (((isDef_pairMem htr).relabel (![1, 0, 4] : Fin 3 → Fin 9)).iff
          (StDef.ex (((isDef_pairMem htr).relabel (![2, 0, 8] : Fin 3 → Fin 10)).and
            ((isDef_pairMem htr).relabel (![0, 1, 6] : Fin 3 → Fin 10))))))).and <|
        (stDef_pairMem_const htr ⟨enc1, henc1M⟩ 2 1).and <|
        (hP3_2.relabel (![4, 1, 0] : Fin 3 → Fin 7)).and
        ((isDef_isPair htr).relabel (![5, 0, 6] : Fin 3 → Fin 7)))))))).sep_mem
      htr hcomp (hrud.prod_mem hFωΩ₂M hω2M)
  have hencFInj : ZFSet.IsZFInjection FωΩ₂ M.modelOmegaTwo.toZFSet encF := by
    refine ⟨⟨ZFSet.sep_subset, fun f hf ↦ ?_⟩, fun f₁ _ f₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨hfM, hfFunc⟩ := mem_funcSpaceIn_iff.mp hf
      obtain ⟨γ₀, hγ₀ω2, hγ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal
        hω2Reg (hωSpec.1.trans hω2Spec.1) hfM hfFunc
      let S : Set Ordinal.{u} :=
        {γ : Ordinal.{u} | γ < M.modelOmegaTwo ∧ ZFSet.IsFunc Ordinal.omega0.toZFSet γ.toZFSet f}
      have hSne : S.Nonempty := ⟨γ₀, hγ₀ω2, ⟨fun q hq ↦ by
        obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hq)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hγ₀Bnd a ha b hq⟩, hfFunc.2⟩⟩
      let γ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
      obtain ⟨hγω2, hfγ⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
      have hγMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγω2
      have hmin : ∀ γ' : M, γ'.1 ∈ γ.toZFSet → ¬ ZFSet.IsFunc Ordinal.omega0.toZFSet γ'.1 f :=
        fun γ' hlt hf' ↦ by
          obtain ⟨ζ, hζγ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
          exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
            ⟨hζγ.trans hγω2, hEq ▸ hf'⟩ hζγ
      obtain ⟨i, hγi, hγiU⟩ := hsel2F.2 γ.toZFSet hγMem
      obtain ⟨_, γ₀', i₀, _, hpEq, hiInj⟩ := ZFSet.mem_sep.mp (hsel2R _ _ hγi)
      obtain ⟨eγ0, ei0⟩ := ZFSet.pair_injective hpEq
      have hiInj' : ZFSet.IsZFInjection γ.toZFSet M.modelOmegaOne.toZFSet i := eγ0 ▸ ei0 ▸ hiInj
      let g := ZFSet.funcComp Ordinal.omega0.toZFSet M.modelOmegaOne.toZFSet f i
      have hgM : g ∈ M := hZF.funcComp_mem hωM (htr.mem_of_mem hω2M hγMem) hω1M hfM
        (pair_right_mem htr (htr.mem_of_mem hsel2M hγi)) hfγ.1
      have hgF : g ∈ FωΩ₁ := mem_funcSpaceIn_iff.mpr ⟨hgM, ZFSet.isFunc_funcComp hfγ hiInj'.1⟩
      obtain ⟨c, hgc, hgcU⟩ := henc1Inj.1.2 g hgF
      have hcω1 := (ZFSet.pair_mem_prod.mp (henc1Inj.1.1 hgc)).2
      obtain ⟨w, hw, hwU⟩ := hπ2.1.2 (ZFSet.pair γ.toZFSet c)
        (ZFSet.pair_mem_prod.mpr ⟨hγMem, omegaOne_subset_omegaTwo hω1Leω2 hcω1⟩)
      have hwω2 := (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw)).2
      have hgChar : ∀ n b : M, ZFSet.pair n.1 b.1 ∈ g ↔
          ∃ a : M, ZFSet.pair n.1 a.1 ∈ f ∧ ZFSet.pair a.1 b.1 ∈ i := fun n b ↦ by
        rw [ZFSet.pair_mem_funcComp_iff]
        exact ⟨fun ⟨_, _, a, hna, hab⟩ ↦
            ⟨⟨a, htr.mem_of_mem (htr.mem_of_mem hω2M hγMem)
              (ZFSet.pair_mem_prod.mp (hfγ.1 hna)).2⟩, hna, hab⟩,
          fun ⟨a, hna, hab⟩ ↦ ⟨(ZFSet.pair_mem_prod.mp (hfγ.1 hna)).1,
            (ZFSet.pair_mem_prod.mp (hiInj'.1.1 hab)).2, a.1, hna, hab⟩⟩
      refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hf, hwω2⟩,
        ⟨f, hfM⟩, ⟨_, htr.mem_of_mem hω2M hγMem⟩,
        ⟨i, pair_right_mem htr (htr.mem_of_mem hsel2M hγi)⟩, ⟨g, hgM⟩,
        ⟨c, htr.mem_of_mem hω1M hcω1⟩, ⟨w, htr.mem_of_mem hω2M hwω2⟩,
        hf, hγMem, hfγ, hmin, hγi, hgF, hgChar, hgc, hw, rfl⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, f', γ', i', g', c', w'', _, hγ'ω2, hf'γ', hmin', hγ'i', _, hg'Ch, hg'c',
        hw'', hpEq'⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨ef, ew⟩ := ZFSet.pair_injective hpEq'
      obtain ⟨ζ, _, hγ'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hγ'ω2
      have hζγ : ζ = γ := by
        rcases lt_trichotomy ζ γ with hlt | rfl | hgt
        · exact (hmin γ' (hγ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (ef ▸ hf'γ')).elim
        · rfl
        · exact (hmin' ⟨_, htr.mem_of_mem hω2M hγMem⟩
            (hγ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (ef.symm ▸ hfγ)).elim
      have eγ : γ'.1 = γ.toZFSet := hγ'Eq.symm.trans (by rw [hζγ])
      have ei : i'.1 = i := hγiU i'.1 (eγ ▸ hγ'i')
      have eg : g'.1 = g := ZFSet.ext fun q ↦ by
        refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
        · obtain ⟨n, hn, b, hb, rfl⟩ :=
            ZFSet.mem_prod.mp ((mem_funcSpaceIn_iff.mp ‹g'.1 ∈ FωΩ₁›).2.1 hq)
          obtain ⟨a, hna, hab⟩ := (hg'Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hb⟩).mp hq
          exact (hgChar ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hb⟩).mpr ⟨a, ef ▸ hna, ei ▸ hab⟩
        · obtain ⟨n, hn, b, hb, rfl⟩ := ZFSet.mem_prod.mp ((mem_funcSpaceIn_iff.mp hgF).2.1 hq)
          obtain ⟨a, hna, hab⟩ := (hgChar ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hb⟩).mp hq
          exact (hg'Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hb⟩).mpr ⟨a, ef.symm ▸ hna, ei.symm ▸ hab⟩
      have ec : c'.1 = c := hgcU c'.1 (eg ▸ hg'c')
      exact ew.trans (hwU w''.1 (eγ ▸ ec ▸ hw''))
    · obtain ⟨_, f₁', γ₁, i₁, g₁, c₁, w₁, _, _, hf₁γ, _, hβ₁i₁, _, hg₁Ch, hg₁c₁, hw₁, hp1⟩ :=
        ZFSet.mem_sep.mp h1
      obtain ⟨_, f₂', γ₂, i₂, g₂, c₂, w₂, _, _, hf₂γ, _, hβ₂i₂, _, hg₂Ch, hg₂c₂, hw₂, hp2⟩ :=
        ZFSet.mem_sep.mp h2
      obtain ⟨ef1, ew1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ef2, ew2⟩ := ZFSet.pair_injective hp2
      have hγc := hπ2.2 _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw₁)).1
        _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw₂)).1 w₁.1 hw₁ (ew1.symm.trans ew2 ▸ hw₂)
      obtain ⟨eγ, ec⟩ := ZFSet.pair_injective hγc
      have ei : i₁.1 = i₂.1 :=
        (hsel2F.2 γ₁.1 (ZFSet.pair_mem_prod.mp (hsel2F.1 hβ₁i₁)).1).unique hβ₁i₁ (eγ ▸ hβ₂i₂)
      have eg : g₁.1 = g₂.1 := henc1Inj.2 g₁.1 (ZFSet.pair_mem_prod.mp (henc1Inj.1.1 hg₁c₁)).1
        g₂.1 (ZFSet.pair_mem_prod.mp (henc1Inj.1.1 hg₂c₂)).1 c₁.1 hg₁c₁ (ec ▸ hg₂c₂)
      obtain ⟨_, γ₀, i₀, _, hpR, hiInj⟩ := ZFSet.mem_sep.mp (hsel2R _ _ hβ₁i₁)
      obtain ⟨eγ0, ei0⟩ := ZFSet.pair_injective hpR
      have hiInj' : ZFSet.IsZFInjection γ₁.1 M.modelOmegaOne.toZFSet i₁.1 := eγ0 ▸ ei0 ▸ hiInj
      rw [ef1, ef2]
      apply ZFSet.ext; intro p
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨n, hn, a, ha, rfl⟩ := ZFSet.mem_prod.mp (hf₁γ.1 hp)
        obtain ⟨b, hab, _⟩ := hiInj'.1.2 a ha
        have hbω1 := (ZFSet.pair_mem_prod.mp (hiInj'.1.1 hab)).2
        have hnbg1 : ZFSet.pair n b ∈ g₁.1 :=
          (hg₁Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hbω1⟩).mpr ⟨⟨a, htr.mem_of_mem γ₁.2 ha⟩, hp, hab⟩
        obtain ⟨a', hna', ha'b⟩ :=
          (hg₂Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hbω1⟩).mp (eg ▸ hnbg1)
        have ea := hiInj'.2 a ha a'.1 (eγ ▸ (ZFSet.pair_mem_prod.mp (hf₂γ.1 hna')).2)
          b hab (ei ▸ ha'b)
        exact ea ▸ hna'
      · obtain ⟨n, hn, a, ha, rfl⟩ := ZFSet.mem_prod.mp (hf₂γ.1 hp)
        obtain ⟨b, hab, _⟩ := hiInj'.1.2 a (eγ ▸ ha)
        have hbω1 := (ZFSet.pair_mem_prod.mp (hiInj'.1.1 hab)).2
        have hnbg2 : ZFSet.pair n b ∈ g₂.1 :=
          (hg₂Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hbω1⟩).mpr ⟨⟨a, htr.mem_of_mem γ₂.2 ha⟩, hp, ei ▸ hab⟩
        obtain ⟨a', hna', ha'b⟩ :=
          (hg₁Ch ⟨n, htr.mem_of_mem hωM hn⟩
            ⟨b, htr.mem_of_mem hω1M hbω1⟩).mp (eg.symm ▸ hnbg2)
        have ea := hiInj'.2 a (eγ ▸ ha) a'.1 (ZFSet.pair_mem_prod.mp (hf₁γ.1 hna')).2
          b hab ha'b
        exact ea ▸ hna'
  exact ⟨encF, hencFM, hencFInj⟩

/-- In `M`, `niceOmegaSet M` injects into `(ω₂^M)^ω` via `c.c.c.` countable antichain coding. -/
private theorem exists_inj_niceOmega_funcSpaceOmegaOmegaTwo {M : ZFClass.{u}}
    (hM : M.IsZFCModel) (hCCC : M.HasModelCCC (cohenPSet M) (cohenLeSet M) ∅)
    {encF : ZFSet.{u}} (hencFM : encF ∈ M)
    (hencFInj : ZFSet.IsZFInjection (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet)
      M.modelOmegaTwo.toZFSet encF) :
    ∃ encNice ∈ M,
      ZFSet.IsZFInjection (niceOmegaSet M)
        (M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet) encNice := by
  classical
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem hZF
  have hωSpec := hZF.modelOmegaOne_spec
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  have hω1Leω2 : M.modelOmegaOne ≤ M.modelOmegaTwo := hω2Spec.1.le
  obtain ⟨π2, hπ2M, hπ2⟩ :=
    hZF.stExst_isZFInjection_prod_self (hωSpec.1.le.trans hω1Leω2) hω2Card
  let two : ZFSet.{u} := {∅, {∅}}
  have htwoSubΩ₂ : two ⊆ M.modelOmegaTwo.toZFSet := fun u hu ↦ by
    rcases ZFSet.mem_insert_iff.mp hu with rfl | hu1
    · exact Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1))
    · rw [ZFSet.mem_singleton.mp hu1]
      have h1 : (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
        rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
          Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      change (insert (∅ : ZFSet.{u}) ∅ : ZFSet.{u}) ∈ M.modelOmegaTwo.toZFSet
      rw [h1]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.natCast_lt_omega0 1).trans (hωSpec.1.trans hω2Spec.1))
  obtain ⟨fFin, hfFinM, hfFinInj⟩ :=
    hZF.finPartialFuncsIn_inj (hωSpec.1.le.trans hω1Leω2) hω2Card
  let ιP := ((cohenPSet M).prod M.modelOmegaTwo.toZFSet).sep fun z ↦
    ∃ p y : M, z = ZFSet.pair p.1 y.1 ∧ ZFSet.pair p.1 y.1 ∈ fFin
  have hιPM : ιP ∈ M :=
    (StDef.ex (StDef.ex (((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
      (stDef_pairMem_const htr ⟨fFin, hfFinM⟩ 1 0)))).sep_mem
      htr hcomp (hrud.prod_mem hPM hω2M)
  have hιPInj : ZFSet.IsZFInjection (cohenPSet M) M.modelOmegaTwo.toZFSet ιP := by
    have hPSubFin : cohenPSet M ⊆
        M.finPartialFuncsIn M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet := by
      intro z hz
      obtain ⟨q, rfl⟩ := (mem_cohenPSet_iff hZF hω2M).mp hz
      refine mem_finPartialFuncsIn_iff.mpr ⟨fun u hu ↦ ?_, q.toZFSet_mem hZF hω2M,
        ⟨fun u hu ↦ q.toZFSet_isZFPartialFunc.1 u hu, q.toZFSet_isZFPartialFunc.2⟩, ?_⟩
      · obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hu
        exact ZFSet.pair_mem_prod.mpr ⟨x.1.2, htwoSubΩ₂ (boolToZF_mem_twoSet x.2)⟩
      · refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hZF.stDmMem (q.toZFSet_mem hZF hω2M), ?_⟩
        have hsub : q.toZFSet.dom ⊆ ZFSet.iUnion fun x : q.dom ↦ {x.1.1} := fun u hu ↦ by
          obtain ⟨v, huv⟩ := ZFSet.mem_dom_iff.mp hu
          obtain ⟨x, hx, hpair⟩ := CohenCond.mem_toZFSet_iff.mp huv
          obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
          exact ZFSet.mem_iUnion.mpr ⟨⟨x.1, CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩⟩,
            ZFSet.mem_singleton.mpr rfl⟩
        refine (ZFSet.card_le_of_subset hsub).trans_lt ?_
        apply Cardinal.lift_lt.{u, u + 1}.mp
        rw [← ZFSet.cardinalMk_coe_sort, Cardinal.lift_aleph0]
        have hsurj : Function.Surjective
            (fun x : q.dom ↦ (⟨x.1.1, ZFSet.mem_iUnion.mpr ⟨x, ZFSet.mem_singleton.mpr rfl⟩⟩ :
              ↥(ZFSet.iUnion fun y : q.dom ↦ {y.1.1}))) := by
          rintro ⟨u, hu⟩
          obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.mp hu
          exact ⟨x, Subtype.ext (ZFSet.mem_singleton.mp hx).symm⟩
        exact (Cardinal.mk_le_of_surjective hsurj).trans_lt Cardinal.mk_lt_aleph0
    refine ⟨⟨ZFSet.sep_subset, fun p hp ↦ ?_⟩, fun p₁ hp₁ p₂ hp₂ y h1 h2 ↦ ?_⟩
    · obtain ⟨y, hpy, hyU⟩ := hfFinInj.1.2 p (hPSubFin hp)
      have hyΩ₂ := (ZFSet.pair_mem_prod.mp (hfFinInj.1.1 hpy)).2
      refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hyΩ₂⟩,
        ⟨p, htr.mem_of_mem hPM hp⟩, ⟨y, htr.mem_of_mem hω2M hyΩ₂⟩, rfl, hpy⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨_, _, _, hEq, hpy'⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨ep, ey⟩ := ZFSet.pair_injective hEq
      rw [← ep] at hpy'
      exact ey.trans (hyU _ hpy')
    · obtain ⟨_, _, _, hEq1, h1f⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, _, _, hEq2, h2f⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hyEq⟩ := ZFSet.pair_injective hEq2
      exact hfFinInj.2 _ (hPSubFin hp₁) _ (hPSubFin hp₂) _ h1f (hyEq ▸ h2f)
  let FωΩ₂ := M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet
  have hFωΩ₂M : FωΩ₂ ∈ M := hZF.funcSpaceIn_mem hωM hω2M
  let CntP := (M.powersetIn (cohenPSet M)).sep M.IsModelCountable
  have hCntPM : CntP ∈ M :=
    (isDef_isModelCountable htr hωM).sep_mem htr hcomp (hZF.powersetIn_mem hPM)
  let Rcp := (CntP.prod FωΩ₂).sep fun z ↦ ∃ A f : M,
    A.1 ∈ CntP ∧ f.1 ∈ FωΩ₂ ∧ z = ZFSet.pair A.1 f.1 ∧
    ((A.1 = ∅ ∧ ∀ n : M, n.1 ∈ Ordinal.omega0.toZFSet → ZFSet.pair n.1 ∅ ∈ f.1) ∨
      (A.1 ≠ ∅ ∧ ∀ y : M, (∃ n : M, ZFSet.pair n.1 y.1 ∈ f.1) ↔
        ∃ p : M, p.1 ∈ A.1 ∧ ZFSet.pair p.1 y.1 ∈ ιP))
  have hRcpM : Rcp ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨CntP, hCntPM⟩).and <|
        (StDef.of_mem_const 0 ⟨FωΩ₂, hFωΩ₂M⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (((StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).and
            (StDef.all ((StDef.of_mem_const 0 ⟨_, hωM⟩).imp
              (((isDef_pairMem htr).relabel ![1, 0, 2]).fix ⟨∅, hrud.empty_mem⟩
                |>.relabel ![0, 1])))).or
          (((StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).not).and
            (StDef.all ((StDef.ex ((isDef_pairMem htr).relabel ![0, 1, 2])).iff
              (StDef.ex ((StDef.of_mem 0 3).and
                (stDef_pairMem_const htr ⟨ιP, hιPM⟩ 0 1))))))))).sep_mem
      htr hcomp (hrud.prod_mem hCntPM hFωΩ₂M)
  have h0ω2 : (∅ : ZFSet.{u}) ∈ M.modelOmegaTwo.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1))
  have hRcpTot : ∀ A ∈ CntP, ∃ f ∈ FωΩ₂, ZFSet.pair A f ∈ Rcp := fun A hAC ↦ by
    obtain ⟨hAP, hAcnt⟩ := ZFSet.mem_sep.mp hAC
    obtain ⟨hAPSub, hAM⟩ := mem_powersetIn_iff.mp hAP
    by_cases hAE : A = ∅
    · let f0 := Ordinal.omega0.toZFSet.prod {∅}
      have hf0M : f0 ∈ M := hrud.prod_mem hωM (hrud.singleton_mem hrud.empty_mem)
      have hf0 : f0 ∈ FωΩ₂ := mem_funcSpaceIn_iff.mpr ⟨hf0M,
        fun q hq ↦ let ⟨n, hn, b, hb, hEq⟩ := ZFSet.mem_prod.mp hq
          hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mp hb ▸ h0ω2⟩,
        fun n hn ↦ ⟨∅, ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩,
          fun b hb ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hb).2⟩⟩
      exact ⟨f0, hf0, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hAC, hf0⟩,
        ⟨A, hAM⟩, ⟨f0, hf0M⟩, hAC, hf0, rfl, .inl ⟨hAE, fun n hn ↦
          ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩⟩⟩⟩
    · have hne : ∃ a₀, a₀ ∈ A := by
        by_contra h; exact hAE (ZFSet.ext fun z ↦
          ⟨fun hz ↦ (h ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
      obtain ⟨a₀, ha₀A⟩ := hne
      obtain ⟨_, h, hhM, hh⟩ := hAcnt
      obtain ⟨y₀, ha₀y₀, _⟩ := hιPInj.1.2 a₀ (hAPSub ha₀A)
      have hy₀ω2 := (ZFSet.pair_mem_prod.mp (hιPInj.1.1 ha₀y₀)).2
      let f := (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun q ↦ ∃ n y : M,
        n.1 ∈ Ordinal.omega0.toZFSet ∧ y.1 ∈ M.modelOmegaTwo.toZFSet ∧ q = ZFSet.pair n.1 y.1 ∧
        ((∃ x : M, x.1 ∈ A ∧ ZFSet.pair x.1 n.1 ∈ h ∧ ZFSet.pair x.1 y.1 ∈ ιP) ∨
          ((¬ ∃ x : M, x.1 ∈ A ∧ ZFSet.pair x.1 n.1 ∈ h) ∧ y.1 = y₀))
      have hfM : f ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
          StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
            ((StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and <|
              (stDef_pairMem_const htr ⟨h, hhM⟩ 0 2).and <|
              (stDef_pairMem_const htr ⟨ιP, hιPM⟩ 0 1))).or
              (((StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and
                (stDef_pairMem_const htr ⟨h, hhM⟩ 0 2))).not).and
                (StDef.of_const_eq 0 ⟨y₀, htr.mem_of_mem hω2M hy₀ω2⟩))))).sep_mem htr hcomp
          (hrud.prod_mem hωM hω2M)
      have hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet f := by
        refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
        by_cases hex : ∃ x ∈ A, ZFSet.pair x n ∈ h
        · obtain ⟨x, hxA, hxn⟩ := hex
          obtain ⟨y, hxy, hxyU⟩ := hιPInj.1.2 x (hAPSub hxA)
          have hyω2 := (ZFSet.pair_mem_prod.mp (hιPInj.1.1 hxy)).2
          refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hyω2⟩,
              ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y, htr.mem_of_mem hω2M hyω2⟩, hn, hyω2, rfl,
              .inl ⟨⟨x, htr.mem_of_mem hAM hxA⟩, hxA, hxn, hxy⟩⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, n', y'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
          obtain ⟨en, ey⟩ := ZFSet.pair_injective hpEq
          rcases hdisj with ⟨x', hx'A, hx'n, hx'y'⟩ | ⟨hno, _⟩
          · have ex := hh.2 x'.1 hx'A x hxA n (en ▸ hx'n) hxn
            exact ey.trans (hxyU y''.1 (ex ▸ hx'y'))
          · exact (hno ⟨⟨x, htr.mem_of_mem hAM hxA⟩, hxA, en.symm ▸ hxn⟩).elim
        · refine ⟨y₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hy₀ω2⟩,
              ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y₀, htr.mem_of_mem hω2M hy₀ω2⟩, hn, hy₀ω2, rfl,
              .inr ⟨fun ⟨x, hxA, hxn⟩ ↦ hex ⟨x.1, hxA, hxn⟩, rfl⟩⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, n', y'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
          obtain ⟨en, ey⟩ := ZFSet.pair_injective hpEq
          rcases hdisj with ⟨x', hx'A, hx'n, _⟩ | ⟨_, hyEq⟩
          · exact (hex ⟨x'.1, hx'A, en ▸ hx'n⟩).elim
          · exact ey.trans hyEq
      have hfIn : f ∈ FωΩ₂ := mem_funcSpaceIn_iff.mpr ⟨hfM, hfFunc⟩
      refine ⟨f, hfIn, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hAC, hfIn⟩,
        ⟨A, hAM⟩, ⟨f, hfM⟩, hAC, hfIn, rfl, .inr ⟨hAE, fun y ↦ ?_⟩⟩⟩
      constructor
      · rintro ⟨n, hny⟩
        dsimp only at hny
        obtain ⟨_, n', y', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hny
        obtain ⟨_, ey⟩ := ZFSet.pair_injective hpEq
        rcases hdisj with ⟨x, hxA, _, hxy⟩ | ⟨_, hyEq⟩
        · exact ⟨x, hxA, ey.symm ▸ hxy⟩
        · exact ⟨⟨a₀, htr.mem_of_mem hAM ha₀A⟩, ha₀A, ey.symm ▸ hyEq ▸ ha₀y₀⟩
      · rintro ⟨x, hxA, hxy⟩
        obtain ⟨n, hxn, _⟩ := hh.1.2 x.1 hxA
        have hnω := (ZFSet.pair_mem_prod.mp (hh.1.1 hxn)).2
        have hyω2 := (ZFSet.pair_mem_prod.mp (hιPInj.1.1 hxy)).2
        refine ⟨⟨n, htr.mem_of_mem hωM hnω⟩, ?_⟩
        change ZFSet.pair n y.1 ∈ f
        exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hyω2⟩,
          ⟨n, htr.mem_of_mem hωM hnω⟩, y, hnω, hyω2, rfl, .inl ⟨x, hxA, hxn, hxy⟩⟩
  obtain ⟨selCp, hselCpM, hselCpF, hselCpR⟩ := hM.exists_choice_func hCntPM hFωΩ₂M hRcpM hRcpTot
  let one : ZFSet.{u} := insert ∅ ∅
  have h1M : one ∈ M := hrud.insert_mem hrud.empty_mem hrud.empty_mem
  have h1ω2 : one ∈ M.modelOmegaTwo.toZFSet := by
    have hEq : one = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
    exact hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((Ordinal.natCast_lt_omega0 1).trans (hωSpec.1.trans hω2Spec.1))
  have h01 : (∅ : ZFSet.{u}) ≠ one := fun h ↦ by
    have h1 : (∅ : ZFSet.{u}) ∈ one := ZFSet.mem_insert_iff.mpr (.inl rfl)
    rw [← h] at h1; exact ZFSet.notMem_empty ∅ h1
  let encCp := (CntP.prod M.modelOmegaTwo.toZFSet).sep fun q ↦ ∃ A f c t w : M,
    A.1 ∈ CntP ∧ ZFSet.pair A.1 f.1 ∈ selCp ∧ ZFSet.pair f.1 c.1 ∈ encF ∧
    ((A.1 = ∅ ∧ t.1 = ∅) ∨ (A.1 ≠ ∅ ∧ t.1 = one)) ∧
    ZFSet.pair (ZFSet.pair t.1 c.1) w.1 ∈ π2 ∧ q = ZFSet.pair A.1 w.1
  have hencCpM : encCp ∈ M := by
    have hPair3 := isDef_pairPairMem htr hrud hπ2M
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 4 ⟨CntP, hCntPM⟩).and <|
        (stDef_pairMem_const htr ⟨selCp, hselCpM⟩ 4 3).and <|
        (stDef_pairMem_const htr ⟨encF, hencFM⟩ 3 2).and <|
        (((StDef.of_const_eq 4 ⟨∅, hrud.empty_mem⟩).and
          (StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)).or
          (((StDef.of_const_eq 4 ⟨∅, hrud.empty_mem⟩).not).and
            (StDef.of_const_eq 1 ⟨one, h1M⟩))).and <|
        (hPair3.relabel (![1, 2, 0] : Fin 3 → Fin 6)).and <|
        ((isDef_isPair htr).relabel (![4, 0, 5] : Fin 3 → Fin 6))))))).sep_mem
      htr hcomp (hrud.prod_mem hCntPM hω2M)
  have hencCpInj : ZFSet.IsZFInjection CntP M.modelOmegaTwo.toZFSet encCp := by
    refine ⟨⟨ZFSet.sep_subset, fun A hA ↦ ?_⟩, fun A₁ _ A₂ _ w h1 h2 ↦ ?_⟩
    · obtain ⟨f, hAf, hAfU⟩ := hselCpF.2 A hA
      have hfF := (ZFSet.pair_mem_prod.mp (hselCpF.1 hAf)).2
      obtain ⟨c, hfc, hfcU⟩ := hencFInj.1.2 f hfF
      have hcω2 := (ZFSet.pair_mem_prod.mp (hencFInj.1.1 hfc)).2
      let t : ZFSet.{u} := if A = ∅ then ∅ else one
      have htω2 : t ∈ M.modelOmegaTwo.toZFSet := by dsimp [t]; split_ifs <;> assumption
      have htSpec : (A = ∅ ∧ t = ∅) ∨ (A ≠ ∅ ∧ t = one) := by
        dsimp [t]; by_cases h : A = ∅ <;> simp [h]
      obtain ⟨w, hw, hwU⟩ := hπ2.1.2 (ZFSet.pair t c) (ZFSet.pair_mem_prod.mpr ⟨htω2, hcω2⟩)
      have hwω2 := (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw)).2
      refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hwω2⟩,
          ⟨A, htr.mem_of_mem hCntPM hA⟩, ⟨f, htr.mem_of_mem hFωΩ₂M hfF⟩,
          ⟨c, htr.mem_of_mem hω2M hcω2⟩, ⟨t, htr.mem_of_mem hω2M htω2⟩,
          ⟨w, htr.mem_of_mem hω2M hwω2⟩, hA, hAf, hfc, htSpec, hw, rfl⟩, fun w' hw' ↦ ?_⟩
      obtain ⟨_, A', f', c', t', w'', _, hAf', hf'c', ht', hw'', hpEq⟩ := ZFSet.mem_sep.mp hw'
      obtain ⟨eA, ew⟩ := ZFSet.pair_injective hpEq
      have ef : f'.1 = f := hAfU f'.1 (eA ▸ hAf')
      have ec : c'.1 = c := hfcU c'.1 (ef ▸ hf'c')
      have et : t'.1 = t := by
        rcases htSpec with ⟨h0, htE⟩ | ⟨hne, htO⟩
        · rcases ht' with ⟨_, ht'E⟩ | ⟨hne', _⟩
          · exact ht'E.trans htE.symm
          · exact (hne' (eA.symm.trans h0)).elim
        · rcases ht' with ⟨h0', _⟩ | ⟨_, ht'O⟩
          · exact (hne (eA.trans h0')).elim
          · exact ht'O.trans htO.symm
      exact ew.trans (hwU w''.1 (et ▸ ec ▸ hw''))
    · obtain ⟨_, A₁', f₁, c₁, t₁, w₁, hA₁C, hA₁f₁, hf₁c₁, ht₁, hw₁, hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, A₂', f₂, c₂, t₂, w₂, hA₂C, hA₂f₂, hf₂c₂, ht₂, hw₂, hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eA1, ew1⟩ := ZFSet.pair_injective hp1
      obtain ⟨eA2, ew2⟩ := ZFSet.pair_injective hp2
      have htc := hπ2.2 _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw₁)).1
        _ (ZFSet.pair_mem_prod.mp (hπ2.1.1 hw₂)).1 w₁.1 hw₁ (ew1.symm.trans ew2 ▸ hw₂)
      obtain ⟨et, ec⟩ := ZFSet.pair_injective htc
      rw [eA1, eA2]
      rcases ht₁ with ⟨h1E, ht1E⟩ | ⟨h1NE, ht1O⟩ <;> rcases ht₂ with ⟨h2E, ht2E⟩ | ⟨h2NE, ht2O⟩
      · exact h1E.trans h2E.symm
      · exact (h01 (ht1E.symm.trans (et.trans ht2O))).elim
      · exact (h01 (ht2E.symm.trans (et.symm.trans ht1O))).elim
      · have ef : f₁.1 = f₂.1 := hencFInj.2 f₁.1 (ZFSet.pair_mem_prod.mp (hselCpF.1 hA₁f₁)).2
          f₂.1 (ZFSet.pair_mem_prod.mp (hselCpF.1 hA₂f₂)).2 c₁.1 hf₁c₁ (ec ▸ hf₂c₂)
        obtain ⟨_, A₁'', f₁'', _, _, hpR1, hR1⟩ := ZFSet.mem_sep.mp (hselCpR _ _ hA₁f₁)
        obtain ⟨_, A₂'', f₂'', _, _, hpR2, hR2⟩ := ZFSet.mem_sep.mp (hselCpR _ _ hA₂f₂)
        obtain ⟨e1A, e1f⟩ := ZFSet.pair_injective hpR1
        obtain ⟨e2A, e2f⟩ := ZFSet.pair_injective hpR2
        have hch1 := hR1.resolve_left fun h ↦ h1NE (e1A.trans h.1)
        have hch2 := hR2.resolve_left fun h ↦ h2NE (e2A.trans h.1)
        have hA₁X := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hA₁C).1).1
        have hA₂X := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hA₂C).1).1
        apply ZFSet.ext; intro x
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · obtain ⟨y, hxy, _⟩ := hιPInj.1.2 x (hA₁X hx)
          have hyM := pair_right_mem htr (htr.mem_of_mem hιPM hxy)
          have hny := (hch1.2 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem A₁'.2 hx⟩, e1A ▸ hx, hxy⟩
          have hny' : ∃ n : M, ZFSet.pair n.1 y ∈ f₂''.1 := by
            obtain ⟨n, hn⟩ := hny; exact ⟨n, by rw [← e2f, ← ef, e1f]; exact hn⟩
          obtain ⟨x₂, hx₂, hx₂y⟩ := (hch2.2 ⟨y, hyM⟩).mp hny'
          have ex := hιPInj.2 x (hA₁X hx) x₂.1 (hA₂X (e2A.symm ▸ hx₂)) y hxy hx₂y
          exact ex ▸ e2A.symm ▸ hx₂
        · obtain ⟨y, hxy, _⟩ := hιPInj.1.2 x (hA₂X hx)
          have hyM := pair_right_mem htr (htr.mem_of_mem hιPM hxy)
          have hny := (hch2.2 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem A₂'.2 hx⟩, e2A ▸ hx, hxy⟩
          have hny' : ∃ n : M, ZFSet.pair n.1 y ∈ f₁''.1 := by
            obtain ⟨n, hn⟩ := hny; exact ⟨n, by rw [← e1f, ef, e2f]; exact hn⟩
          obtain ⟨x₁, hx₁, hx₁y⟩ := (hch1.2 ⟨y, hyM⟩).mp hny'
          have ex := hιPInj.2 x (hA₂X hx) x₁.1 (hA₁X (e1A.symm ▸ hx₁)) y hxy hx₁y
          exact ex ▸ e1A.symm ▸ hx₁
  -- Encode nice names on `ω` into `FωΩ₂` (hence into `ω₂^M`) inside `M`.
  have acIsCnt : ∀ {An : ZFSet.{u}}, An ∈ M → An ⊆ cohenPSet M →
      (∀ p ∈ An, ∀ q ∈ An, p ≠ q →
        ¬ ∃ r ∈ cohenPSet M, ZFSet.pair r p ∈ cohenLeSet M ∧ ZFSet.pair r q ∈ cohenLeSet M) →
      M.IsModelCountable An := by
    intro An hAnM hAnSub hAC
    obtain ⟨α, hαLt, f, hfM, hf⟩ := hCCC.2.2.2.2.2 An hAnM hAnSub hAC
    have hαM := hZF.stToZFSet_mm_ofle hαLt.le hω1M
    obtain ⟨θ, hθLe, hθC, b, hbM, hb⟩ := hZF.exists_isInnerModelCardinal_bij_ord hαM
    have hθω : θ ≤ Ordinal.omega0 := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (hθLe.trans_lt hαLt) (hωSpec.2.2 θ hlt hθC)
    have hbInv := (ZFSet.isZFBijection_funcInv hb).isZFInjection.mono_codomain fun u hu ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ.trans_le hθω)
    exact ⟨hAnM, ZFSet.funcComp An Ordinal.omega0.toZFSet f (ZFSet.funcInv α.toZFSet θ.toZFSet b),
      hZF.funcComp_mem hAnM hαM hωM hfM (hZF.funcInv_mem hθC.1 hαM hbM) hf.1.1,
      ZFSet.isZFInjection_funcComp hf hbInv⟩
  let Niceω := niceOmegaSet M
  have hNiceM : Niceω ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      refine ⟨fun h n hn p q hp hq hpq ⟨r, hrP, hrp, hrq⟩ ↦
          h n.1 hn p.1 q.1 hp hq hpq ⟨r.1, hrP, hrp, hrq⟩,
        fun h n hn p q hp hq hpq ⟨r, hrP, hrp, hrq⟩ ↦
          h ⟨n, htr.mem_of_mem hωM hn⟩ hn ⟨p, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hp)⟩
            ⟨q, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hq)⟩ hp hq hpq
            ⟨⟨r, htr.mem_of_mem hPM hrP⟩, hrP, hrp, hrq⟩⟩) <|
      StDef.all ((StDef.of_mem_const 0 ⟨_, hωM⟩).imp <|
        StDef.all (StDef.all (((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).imp <|
          ((isDef_pairMem htr).relabel (![2, 0, 3] : Fin 3 → Fin 4)).imp <|
          ((StDef.of_eq 1 0).not.imp <|
            (StDef.ex ((StDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
              (stDef_pairMem_const htr ⟨cohenLeSet M, hLeM⟩ 0 2).and
              (stDef_pairMem_const htr ⟨cohenLeSet M, hLeM⟩ 0 1))).not))))).sep_mem
      htr hcomp (hZF.powersetIn_mem (hrud.prod_mem hωM hPM))
  let encNice := (Niceω.prod FωΩ₂).sep fun z ↦ ∃ σ f : M,
    σ.1 ∈ Niceω ∧ f.1 ∈ FωΩ₂ ∧ z = ZFSet.pair σ.1 f.1 ∧
    ∀ n w : M, n.1 ∈ Ordinal.omega0.toZFSet →
      (ZFSet.pair n.1 w.1 ∈ f.1 ↔
        ∃ A : M, A.1 ∈ CntP ∧ (∀ p : M, p.1 ∈ A.1 ↔ ZFSet.pair n.1 p.1 ∈ σ.1) ∧
          ZFSet.pair A.1 w.1 ∈ encCp)
  have hencNiceM : encNice ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <|
        (StDef.of_mem_const 1 ⟨Niceω, hNiceM⟩).and <|
        (StDef.of_mem_const 0 ⟨FωΩ₂, hFωΩ₂M⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all (StDef.all ((StDef.of_mem_const 1 ⟨_, hωM⟩).imp <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 5)).iff <|
            StDef.ex ((StDef.of_mem_const 0 ⟨CntP, hCntPM⟩).and <|
              (StDef.all ((StDef.of_mem 0 1).iff
                ((isDef_pairMem htr).relabel (![3, 0, 5] : Fin 3 → Fin 7)))).and
              (stDef_pairMem_const htr ⟨encCp, hencCpM⟩ 0 1)))))).sep_mem
      htr hcomp (hrud.prod_mem hNiceM hFωΩ₂M)
  have hencNiceInj : ZFSet.IsZFInjection Niceω FωΩ₂ encNice := by
    refine ⟨⟨ZFSet.sep_subset, fun σ hσ ↦ ?_⟩, fun σ₁ hσ1 σ₂ hσ2 f h1 h2 ↦ ?_⟩
    · obtain ⟨hσSub, hσM⟩ := mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hσ).1
      have hσAC := (ZFSet.mem_sep.mp hσ).2
      let f := (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun q ↦
        ∃ n w : M, q = ZFSet.pair n.1 w.1 ∧
          ∃ A : M, A.1 ∈ CntP ∧ (∀ p : M, p.1 ∈ A.1 ↔ ZFSet.pair n.1 p.1 ∈ σ) ∧
            ZFSet.pair A.1 w.1 ∈ encCp
      have hfM : f ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex (StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
            StDef.ex ((StDef.of_mem_const 0 ⟨CntP, hCntPM⟩).and <|
              (StDef.all ((StDef.of_mem 0 1).iff (stDef_pairMem_const htr ⟨σ, hσM⟩ 3 0))).and
              (stDef_pairMem_const htr ⟨encCp, hencCpM⟩ 0 1)))).sep_mem
          htr hcomp (hrud.prod_mem hωM hω2M)
      have hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet f := by
        refine ⟨ZFSet.sep_subset, fun n hn ↦ ?_⟩
        let An := (cohenPSet M).sep fun p ↦ ZFSet.pair n p ∈ σ
        have hAnM : An ∈ M :=
          ((stDef_pairMem_const htr ⟨σ, hσM⟩ 0 1).fix ⟨n, htr.mem_of_mem hωM hn⟩).sep_mem
            htr hcomp hPM
        have hAnCnt : An ∈ CntP :=
          ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hAnM⟩,
            acIsCnt hAnM ZFSet.sep_subset fun p hp q hq hpq ↦
              hσAC n hn p q (ZFSet.mem_sep.mp hp).2 (ZFSet.mem_sep.mp hq).2 hpq⟩
        obtain ⟨w, hw, hwU⟩ := hencCpInj.1.2 An hAnCnt
        have hwω2 := (ZFSet.pair_mem_prod.mp (hencCpInj.1.1 hw)).2
        have hAnCh : ∀ p : M, p.1 ∈ An ↔ ZFSet.pair n p.1 ∈ σ := fun p ↦ by
          simp only [An, ZFSet.mem_sep]
          exact ⟨And.right, fun hnp ↦ ⟨(ZFSet.pair_mem_prod.mp (hσSub hnp)).2, hnp⟩⟩
        refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hwω2⟩,
          ⟨n, htr.mem_of_mem hωM hn⟩, ⟨w, htr.mem_of_mem hω2M hwω2⟩, rfl,
          ⟨An, hAnM⟩, hAnCnt, hAnCh, hw⟩, fun w' hw' ↦ ?_⟩
        obtain ⟨_, n', w'', hEq, A', _, hA'Ch, hA'w⟩ := ZFSet.mem_sep.mp hw'
        obtain ⟨en, ew⟩ := ZFSet.pair_injective hEq
        have eA : A'.1 = An := ZFSet.ext fun p ↦ by
          by_cases hpM : p ∈ M
          · exact (hA'Ch ⟨p, hpM⟩).trans (en ▸ (hAnCh ⟨p, hpM⟩).symm)
          · exact ⟨fun h ↦ (hpM (htr.mem_of_mem A'.2 h)).elim,
              fun h ↦ (hpM (htr.mem_of_mem hAnM h)).elim⟩
        exact ew.trans (hwU w''.1 (eA ▸ hA'w))
      have hfIn : f ∈ FωΩ₂ := mem_funcSpaceIn_iff.mpr ⟨hfM, hfFunc⟩
      have hfCh : ∀ n w : M, n.1 ∈ Ordinal.omega0.toZFSet →
          (ZFSet.pair n.1 w.1 ∈ f ↔
            ∃ A : M, A.1 ∈ CntP ∧ (∀ p : M, p.1 ∈ A.1 ↔ ZFSet.pair n.1 p.1 ∈ σ) ∧
              ZFSet.pair A.1 w.1 ∈ encCp) := fun n w hnω ↦ by
        simp only [f, ZFSet.mem_sep]
        refine ⟨fun ⟨_, _, _, hEq, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨en, ew⟩ := ZFSet.pair_injective hEq
          obtain ⟨A, hAC, hACh, hAw⟩ := h
          exact ⟨A, hAC, fun p ↦ (hACh p).trans (by rw [en]), ew ▸ hAw⟩
        · obtain ⟨A, hAC, hACh, hAw⟩ := h
          exact ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, (ZFSet.pair_mem_prod.mp (hencCpInj.1.1 hAw)).2⟩,
            n, w, rfl, A, hAC, hACh, hAw⟩
      refine ⟨f, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hσ, hfIn⟩,
        ⟨σ, hσM⟩, ⟨f, hfM⟩, hσ, hfIn, rfl, hfCh⟩, fun f' hf' ↦ ?_⟩
      obtain ⟨_, σ', f'', _, hf'In, hpEq, hf'Ch⟩ := ZFSet.mem_sep.mp hf'
      obtain ⟨eσ, ef'⟩ := ZFSet.pair_injective hpEq
      have hf'Func := (mem_funcSpaceIn_iff.mp (ef' ▸ hf'In)).2
      apply ZFSet.ext; intro q
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨n, hn, w, hw, rfl⟩ := ZFSet.mem_prod.mp (hf'Func.1 hq)
        obtain ⟨A, hAC, hACh, hAw⟩ :=
          (hf'Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hw⟩ hn).mp (ef' ▸ hq)
        exact (hfCh ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hw⟩ hn).mpr
          ⟨A, hAC, fun p ↦ (hACh p).trans (by rw [eσ]), hAw⟩
      · obtain ⟨n, hn, w, hw, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hq)
        obtain ⟨A, hAC, hACh, hAw⟩ :=
          (hfCh ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hw⟩ hn).mp hq
        exact ef'.symm ▸ (hf'Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hw⟩ hn).mpr
          ⟨A, hAC, fun p ↦ (hACh p).trans (by rw [eσ.symm]), hAw⟩
    · obtain ⟨_, σ₁', f₁, _, _, hp1, hf₁Ch⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, σ₂', f₂, _, _, hp2, hf₂Ch⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eσ1, ef1⟩ := ZFSet.pair_injective hp1; obtain ⟨eσ2, ef2⟩ := ZFSet.pair_injective hp2
      have hσ1Sub := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hσ1).1).1
      have hσ2Sub := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hσ2).1).1
      have hσ1AC := (ZFSet.mem_sep.mp hσ1).2; have hσ2AC := (ZFSet.mem_sep.mp hσ2).2
      apply ZFSet.ext; intro q; refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨n, hn, p, hpP, rfl⟩ := ZFSet.mem_prod.mp (hσ1Sub hq)
        let An := (cohenPSet M).sep fun r ↦ ZFSet.pair n r ∈ σ₁
        have hAnM : An ∈ M :=
          ((stDef_pairMem_const htr ⟨σ₁, htr.mem_of_mem hNiceM hσ1⟩ 0 1).fix
            ⟨n, htr.mem_of_mem hωM hn⟩).sep_mem htr hcomp hPM
        have hAnCnt : An ∈ CntP :=
          ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hAnM⟩,
            acIsCnt hAnM ZFSet.sep_subset fun r hr s hs hrs ↦
              hσ1AC n hn r s (ZFSet.mem_sep.mp hr).2 (ZFSet.mem_sep.mp hs).2 hrs⟩
        obtain ⟨w, hAw, _⟩ := hencCpInj.1.2 An hAnCnt
        have hwω2 := (ZFSet.pair_mem_prod.mp (hencCpInj.1.1 hAw)).2
        have hnw1 : ZFSet.pair n w ∈ f₁.1 :=
          (hf₁Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hwω2⟩ hn).mpr
            ⟨⟨An, hAnM⟩, hAnCnt, fun r ↦ by
              simp only [An, ZFSet.mem_sep, eσ1]
              exact ⟨And.right,
                fun hnr ↦ ⟨(ZFSet.pair_mem_prod.mp (hσ1Sub (eσ1 ▸ hnr))).2, hnr⟩⟩, hAw⟩
        obtain ⟨A₂, hA₂C, hA₂Ch, hA₂w⟩ :=
          (hf₂Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hwω2⟩ hn).mp
            (ef2.symm.trans ef1 ▸ hnw1)
        have eA : A₂.1 = An := hencCpInj.2 A₂.1 hA₂C An hAnCnt w hA₂w hAw
        exact eσ2 ▸ (hA₂Ch ⟨p, htr.mem_of_mem hPM hpP⟩).mp (eA.symm ▸ ZFSet.mem_sep.mpr ⟨hpP, hq⟩)
      · obtain ⟨n, hn, p, hpP, rfl⟩ := ZFSet.mem_prod.mp (hσ2Sub hq)
        let An := (cohenPSet M).sep fun r ↦ ZFSet.pair n r ∈ σ₂
        have hAnM : An ∈ M :=
          ((stDef_pairMem_const htr ⟨σ₂, htr.mem_of_mem hNiceM hσ2⟩ 0 1).fix
            ⟨n, htr.mem_of_mem hωM hn⟩).sep_mem htr hcomp hPM
        have hAnCnt : An ∈ CntP :=
          ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hAnM⟩,
            acIsCnt hAnM ZFSet.sep_subset fun r hr s hs hrs ↦
              hσ2AC n hn r s (ZFSet.mem_sep.mp hr).2 (ZFSet.mem_sep.mp hs).2 hrs⟩
        obtain ⟨w, hAw, _⟩ := hencCpInj.1.2 An hAnCnt
        have hwω2 := (ZFSet.pair_mem_prod.mp (hencCpInj.1.1 hAw)).2
        have hnw2 : ZFSet.pair n w ∈ f₂.1 :=
          (hf₂Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hwω2⟩ hn).mpr
            ⟨⟨An, hAnM⟩, hAnCnt, fun r ↦ by
              simp only [An, ZFSet.mem_sep, eσ2]
              exact ⟨And.right,
                fun hnr ↦ ⟨(ZFSet.pair_mem_prod.mp (hσ2Sub (eσ2 ▸ hnr))).2, hnr⟩⟩, hAw⟩
        obtain ⟨A₁, hA₁C, hA₁Ch, hA₁w⟩ :=
          (hf₁Ch ⟨n, htr.mem_of_mem hωM hn⟩ ⟨w, htr.mem_of_mem hω2M hwω2⟩ hn).mp
            (ef1.symm.trans ef2 ▸ hnw2)
        have eA : A₁.1 = An := hencCpInj.2 A₁.1 hA₁C An hAnCnt w hA₁w hAw
        exact eσ1 ▸ (hA₁Ch ⟨p, htr.mem_of_mem hPM hpP⟩).mp (eA.symm ▸ ZFSet.mem_sep.mpr ⟨hpP, hq⟩)
  exact ⟨encNice, hencNiceM, hencNiceInj⟩

/-- **Cardinal and continuum values in the Cohen model**: if $M \models \mathrm{ZFC} + \mathsf{CH}$
and $G$ is $M$-generic for $\mathbb{P} = \mathrm{Fn}(\omega_2^M, 2)$, then $N = M[G]$ is a
transitive $\mathrm{ZFC}$-model class preserving $(\omega_1)^M$ and $(\omega_2)^M$ and
satisfying $(2^{\aleph_0})^N = (\omega_2)^N$. -/
theorem cohenModel_cardinals_and_continuum {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G) :
    let N := M.genericExtension G
    N.IsZFCModel ∧
    N.modelOmegaOne = M.modelOmegaOne ∧
    N.modelOmegaTwo = M.modelOmegaTwo ∧
    N.HasModelContinuumEq N.modelOmegaTwo := by
  classical
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hωM := hZF.stOmg0_toZFSet_mem; have hωSpec := hZF.modelOmegaOne_spec
  obtain ⟨hω1Card, hω1M, hω2Card, hω2M⟩ := modelOmegaTwo_card_mem hZF
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  obtain ⟨hPM, hLeM⟩ := cohenPSet_mem_and_cohenLeSet_mem hZF hω2M
  have hCCC := hasModelCCC_cohen hM; have hP := hCCC.1
  let N := M.genericExtension G
  have hN : N.IsZFCModel :=
    ZFClass.isZFCModel_genericExtension_of_generic hM hP hPM hLeM hrud.empty_mem hG
  have hZFN := hN.isZFModel; have htrN := hZFN.isTransitiveClass
  have hrudN := hZFN.isRudimentaryClosed; have hcompN := hZFN.satisfiesComprehension
  have hsubMN : M ⊆ N := stSubs_genericExtension hZF hrud.empty_mem hG.2.1
  have hω1Eq : N.modelOmegaOne = M.modelOmegaOne := ccc_modelOmegaOne_eq hM hCCC hG
  have hω2Eq : N.modelOmegaTwo = M.modelOmegaTwo :=
    modelOmegaTwo_eq_of_isInnerModelCardinal_iff (ccc_isInnerModelCardinal_iff hM hCCC hG)
      ⟨M.modelOmegaOne, hωSpec.1, hω1Card⟩ ⟨M.modelOmegaTwo, hω2Spec.1, hω2Card⟩
  let PωN := N.powersetIn Ordinal.omega0.toZFSet
  have hωN : Ordinal.omega0.toZFSet ∈ N := hZFN.stOmg0_toZFSet_mem
  have hPωNM : PωN ∈ N := hZFN.powersetIn_mem hωN
  let Niceω := niceOmegaSet M
  have hNiceM : Niceω ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]
      refine ⟨fun h n hn p q hnp hnq hpq ⟨r, hr, hrp, hrq⟩ ↦
          h n hn p q hnp hnq hpq ⟨r, hr, hrp, hrq⟩,
        fun h n hn p q hnp hnq hpq ⟨r, hr, hrp, hrq⟩ ↦
          h ⟨n, htr.mem_of_mem hωM hn⟩ hn
            ⟨p, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hnp)⟩
            ⟨q, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hnq)⟩ hnp hnq hpq
            ⟨⟨r, htr.mem_of_mem hPM hr⟩, hr, hrp, hrq⟩⟩) <|
    StDef.all ((StDef.of_mem_const 0 ⟨_, hωM⟩).imp <|
      StDef.all (StDef.all (((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 4)).imp <|
        ((isDef_pairMem htr).relabel (![2, 0, 3] : Fin 3 → Fin 4)).imp <|
        ((StDef.of_eq 1 0).not.imp <|
          (StDef.ex ((StDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
            (stDef_pairMem_const htr ⟨cohenLeSet M, hLeM⟩ 0 2).and
            (stDef_pairMem_const htr ⟨cohenLeSet M, hLeM⟩ 0 1))).not))))).sep_mem
      htr hcomp (hZF.powersetIn_mem (hrud.prod_mem hωM hPM))
  let FωΩ₂ := M.funcSpaceIn Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet
  have hFωΩ₂M : FωΩ₂ ∈ M := hZF.funcSpaceIn_mem hωM hω2M
  obtain ⟨ι₁, hι₁N, hι₁Inj⟩ := exists_inj_omegaTwo_powersetOmega_in_genericExtension hM hG
  obtain ⟨encF, hencFM, hencFInj⟩ :=
    exists_inj_funcSpaceOmegaOmegaTwo_omegaTwo_under_ch hM hCH
  obtain ⟨encNice, hencNiceM, hencNiceInj⟩ :=
    exists_inj_niceOmega_funcSpaceOmegaOmegaTwo hM hCCC hencFM hencFInj
  obtain ⟨gSet, hgSetN, hgSetIff⟩ :=
    gSet_mem_genericExtension hZF hPM hrud.empty_mem hG
  let encNiceΩ₂ := ZFSet.funcComp Niceω M.modelOmegaTwo.toZFSet encNice encF
  have hencNiceΩ₂M : encNiceΩ₂ ∈ M :=
    hZF.funcComp_mem hNiceM hFωΩ₂M hω2M hencNiceM hencFM hencNiceInj.1.1
  have hencNiceΩ₂Inj : ZFSet.IsZFInjection Niceω M.modelOmegaTwo.toZFSet encNiceΩ₂ :=
    ZFSet.isZFInjection_funcComp hencNiceInj hencFInj
  -- Map `P^N(ω)` injectively into `Niceω` inside `N` via the Uniform Nice Name Lemma.
  let Rnice := (PωN.prod Niceω).sep fun z ↦ ∃ x σ : N,
    x.1 ∈ PωN ∧ σ.1 ∈ Niceω ∧ z = ZFSet.pair x.1 σ.1 ∧
    ∀ n : N, n.1 ∈ Ordinal.omega0.toZFSet →
      (n.1 ∈ x.1 ↔ ∃ p : N, p.1 ∈ gSet ∧ ZFSet.pair n.1 p.1 ∈ σ.1)
  have hRniceN : Rnice ∈ N :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <|
        (StDef.of_mem_const 1 ⟨PωN, hPωNM⟩).and <|
        (StDef.of_mem_const 0 ⟨Niceω, hsubMN hNiceM⟩).and <|
        ((isDef_isPair htrN).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        StDef.all ((StDef.of_mem_const 0 ⟨_, hωN⟩).imp <|
          (StDef.of_mem 0 2).iff <|
            StDef.ex ((StDef.of_mem_const 0 ⟨gSet, hgSetN⟩).and
              ((isDef_pairMem htrN).relabel (![1, 0, 2] : Fin 3 → Fin 5)))))).sep_mem
      htrN hcompN (hrudN.prod_mem hPωNM (hsubMN hNiceM))
  have hRniceTot : ∀ x ∈ PωN, ∃ σ ∈ Niceω, ZFSet.pair x σ ∈ Rnice := fun x hxP ↦ by
    obtain ⟨hxSub, hxN⟩ := mem_powersetIn_iff.mp hxP
    obtain ⟨ρ, hρM, rfl⟩ := hxN
    obtain ⟨σ₀, hσ₀M, hσ₀Dom, hσ₀AC, hσ₀Val⟩ :=
      ZFClass.exists_niceName_subset hM hP hPM hLeM hrud.empty_mem hωM hρM
    let σ := (Ordinal.omega0.toZFSet.prod (cohenPSet M)).sep fun z ↦
      ∃ n p : M, n.1 ∈ Ordinal.omega0.toZFSet ∧ z = ZFSet.pair n.1 p.1 ∧
        ZFSet.pair (ZFSet.checkName ∅ n.1) p.1 ∈ σ₀
    have hChkPair :
        M.StDef 3 (fun zs ↦ ZFSet.pair (ZFSet.checkName ∅ (zs 0).1) (zs 1).1 ∈ (zs 2).1) :=
      StDef.congr (fun zs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨ZFSet.checkName ∅ (zs 0).1, hZF.stChckNam_mem hrud.empty_mem (zs 0).2⟩,
            rfl, h⟩,
          fun ⟨_, e, h⟩ ↦ by rw [← e]; exact h⟩) <|
      StDef.ex
        ((((isDef_isCheckName hZF).fix ⟨∅, hrud.empty_mem⟩).relabel (![1, 0] : Fin 2 → Fin 4)).and
          ((isDef_pairMem htr).relabel (![0, 2, 3] : Fin 3 → Fin 4)))
    have hσM : σ ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex (StDef.ex <|
          (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
          ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
          (((hChkPair.relabel (![1, 2, 0] : Fin 3 → Fin 3)).fix ⟨σ₀, hσ₀M⟩).relabel
            (![1, 0] : Fin 2 → Fin 3)))).sep_mem
        htr hcomp (hrud.prod_mem hωM hPM)
    have hσNice : σ ∈ Niceω := by
      refine ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hσM⟩,
        fun n hn p q hnp hnq hpq ↦ ?_⟩
      obtain ⟨_, n₁, p₁, _, hEq1, h1⟩ := ZFSet.mem_sep.mp (show ZFSet.pair n p ∈ σ from hnp)
      obtain ⟨_, n₂, p₂, _, hEq2, h2⟩ := ZFSet.mem_sep.mp (show ZFSet.pair n q ∈ σ from hnq)
      obtain ⟨en1, ep1⟩ := ZFSet.pair_injective hEq1
      obtain ⟨en2, ep2⟩ := ZFSet.pair_injective hEq2
      exact hσ₀AC n hn p q (en1 ▸ ep1 ▸ h1) (en2 ▸ ep2 ▸ h2) hpq
    refine ⟨σ, hσNice, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxP, hσNice⟩,
      ⟨ZFSet.nameVal G ρ, htrN.mem_of_mem hPωNM hxP⟩, ⟨σ, hsubMN hσM⟩, hxP, hσNice, rfl,
      fun n hnω ↦ ?_⟩⟩
    dsimp only
    rw [← hσ₀Val G hG hxSub, ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨π, p, hpG, hπp, hπn⟩
      obtain ⟨m, hmω, q, hqP, hpEq⟩ := hσ₀Dom _ hπp
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
      have hmn : m = n.1 := (ZFSet.nameVal_checkName hG.2.1 m).symm.trans hπn
      refine ⟨⟨p, hsubMN (htr.mem_of_mem hPM hqP)⟩, (hgSetIff p).mpr hpG,
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hqP⟩,
          ⟨n.1, htr.mem_of_mem hωM hnω⟩, ⟨p, htr.mem_of_mem hPM hqP⟩, hnω, rfl, hmn ▸ hπp⟩⟩
    · rintro ⟨p, hpg, hnp⟩
      obtain ⟨_, n', p', _, hEq, hchk⟩ := ZFSet.mem_sep.mp (show ZFSet.pair n.1 p.1 ∈ σ from hnp)
      obtain ⟨en, ep⟩ := ZFSet.pair_injective hEq
      exact ⟨ZFSet.checkName ∅ n.1, p.1, (hgSetIff p.1).mp hpg, en ▸ ep ▸ hchk,
        ZFSet.nameVal_checkName hG.2.1 n.1⟩
  obtain ⟨ι₂, hι₂N, hι₂F, hι₂R⟩ := hN.exists_choice_func hPωNM (hsubMN hNiceM) hRniceN hRniceTot
  have hι₂Inj : ZFSet.IsZFInjection PωN Niceω ι₂ := by
    refine ⟨hι₂F, fun x₁ hx₁ x₂ hx₂ σ h1 h2 ↦ ?_⟩
    obtain ⟨_, x₁', σ₁, _, _, hp1, hch1⟩ := ZFSet.mem_sep.mp (hι₂R x₁ σ h1)
    obtain ⟨_, x₂', σ₂, _, _, hp2, hch2⟩ := ZFSet.mem_sep.mp (hι₂R x₂ σ h2)
    obtain ⟨ex1, eσ1⟩ := ZFSet.pair_injective hp1; obtain ⟨ex2, eσ2⟩ := ZFSet.pair_injective hp2
    have eσ : σ₁.1 = σ₂.1 := eσ1.symm.trans eσ2
    apply ZFSet.ext; intro n; refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have hnω := (mem_powersetIn_iff.mp hx₁).1 hn; have hnN := htrN.mem_of_mem hωN hnω
      exact ex2.symm ▸ (hch2 ⟨n, hnN⟩ hnω).mpr
        (by simpa only [eσ] using (hch1 ⟨n, hnN⟩ hnω).mp (ex1 ▸ hn))
    · have hnω := (mem_powersetIn_iff.mp hx₂).1 hn; have hnN := htrN.mem_of_mem hωN hnω
      exact ex1.symm ▸ (hch1 ⟨n, hnN⟩ hnω).mpr
        (by simpa only [eσ] using (hch2 ⟨n, hnN⟩ hnω).mp (ex2 ▸ hn))
  let ι₂Ω₂ := ZFSet.funcComp PωN M.modelOmegaTwo.toZFSet ι₂ encNiceΩ₂
  have hι₂Ω₂N : ι₂Ω₂ ∈ N := hZFN.funcComp_mem hPωNM (hsubMN hNiceM) (hsubMN hω2M) hι₂N
    (hsubMN hencNiceΩ₂M) hι₂Inj.1.1
  obtain ⟨hBij, hhBijN, hhBij⟩ := exists_isZFBijection_of_injections hZFN (hsubMN hω2M) hPωNM
    hι₁N hι₂Ω₂N hι₁Inj (ZFSet.isZFInjection_funcComp hι₂Inj hencNiceΩ₂Inj)
  have hRes : PωN.IsZFBijection N.modelOmegaTwo.toZFSet
      (ZFSet.funcInv PωN M.modelOmegaTwo.toZFSet hBij) := by
    have h0 := ZFSet.isZFBijection_funcInv hhBij
    exact ⟨⟨hω2Eq ▸ h0.1.1, fun a ha ↦ h0.1.2 a ha⟩,
      fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ h0.2.1 a₁ ha₁ a₂ ha₂ b h1 h2, fun b hb ↦ h0.2.2 b (hω2Eq ▸ hb)⟩
  refine ⟨hN, hω1Eq, hω2Eq,
    hω2Eq ▸ (ccc_isInnerModelCardinal_iff hM hCCC hG M.modelOmegaTwo).mpr hω2Card, PωN, hPωNM,
    fun _ ↦ mem_powersetIn_iff.trans and_comm, hPωNM, hω2Eq ▸ hsubMN hω2M,
    ZFSet.funcInv PωN M.modelOmegaTwo.toZFSet hBij,
    hZFN.funcInv_mem (hsubMN hω2M) hPωNM hhBijN, hRes⟩
end CohenContinuum
end Papers.arxiv_2412_11191
end
