module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.Surjectivity
public import Papers.arxiv_2401_06615.BSpincModel

/-!
# Short Exact Sequence for $H^*(bu)$ and Unified Main Theorem

Formalizes Section 5 ($H^*(bu)$) and the unified main basis theorem for
$H^*(bo) = \mathcal{A}//\mathcal{A}_1$ and $H^*(bu) = \mathcal{A}//E_1$ of Donald M. Davis and
W. Stephen Wilson, *The cohomology of the connective spectra for K-theory revisited*
(`arXiv:2401.06615`), under standard Lean axioms.

## Main declarations

- **Short exact sequence $0 \to \Sigma^2(\mathcal{A}//\mathcal{A}_1) \to \mathcal{A}//E_1 \to
  \mathcal{A}//\mathcal{A}_1 \to 0$**: `mulSq2Map`, `mulSq2Map_mk`, `buToBoProj`, `buToBoProj_mk`,
  `mulSq2Map_injective`, `buToBoProj_surjective`, `range_mulSq2Map_eq_ker_buToBoProj`,
  `exact_mulSq2Map_buToBoProj`, `bo_bu_bo_exact`, `bo_bu_bo_exact_steenrod`.
- **Basis for $H^*(bu)$ and unified Theorem `main`**: `buBasis_span_eq_top`, `buBasis`,
  `buBasis_apply`, `buToBSpincThom_injective`, `bu_cyclic_equiv`, `theorem_bu_main`,
  `theorem_main`.

## Source correspondence

`final.tex:353-357, 783-795` (`arXiv:2401.06615`, NYJM 30 (2024),
513–520):
- Section `\label{bu}` (`final.tex:783-795`): `mulSq2Map`, `buToBoProj`, `mulSq2Map_injective`,
  `buToBoProj_surjective`, `range_mulSq2Map_eq_ker_buToBoProj`, `exact_mulSq2Map_buToBoProj`,
  `bo_bu_bo_exact`, `buBasis_span_eq_top`, `buBasis`, `buToBSpincThom_injective`,
  `theorem_bu_main`.
- Theorem `\label{main}` (`final.tex:353-357`): `theorem_main`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology
open scoped AlgebraicTopology

/-! ### Part 1: Steenrod-Module Maps for the $bo \to bu \to \Sigma^2 bo$ Exact Sequence -/

private lemma sq1_mul_sq2_eq_Q1_add_sq2_mul_Q0 :
    steenrodSqGen 1 * steenrodSqGen 2 = steenrodQ1 + steenrodSqGen 2 * steenrodQ0 := by
  rw [steenrodQ1_def, steenrodQ0_def, add_assoc, zmod2_add_self, add_zero]

private lemma sq2_mul_sq2_eq_sq3_mul_Q0 :
    steenrodSqGen 2 * steenrodSqGen 2 = steenrodSqGen 3 * steenrodQ0 := by
  rw [steenrodQ0_def]
  exact sq2_mul_sq2_eq_sq3_mul_sq1_of_adem satisfiesAdemRelations_steenrodSqGen

private lemma mul_sq2_mem_leftAugIdeal_e1 {x : ModTwoSteenrodAlgebra}
    (hx : x ∈ steenrodLeftAugIdeal (steenrodSubalgAn 1)) :
    x * steenrodSqGen 2 ∈ steenrodLeftAugIdeal steenrodSubalgE1 := by
  rw [steenrodLeftAugIdeal_an_eq_span 1] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    rw [steenrodLeftAugIdeal_e1_eq_span]
    fin_cases k
    · simp only [pow_zero]
      rw [sq1_mul_sq2_eq_Q1_add_sq2_mul_Q0]
      exact Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.smul_mem _ (steenrodSqGen 2) (Submodule.subset_span (Set.mem_insert _ _)))
    · simp only [pow_one]
      rw [sq2_mul_sq2_eq_sq3_mul_Q0]
      exact Submodule.smul_mem _ (steenrodSqGen 3) (Submodule.subset_span (Set.mem_insert _ _))
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx =>
    rw [smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ a hx

/-- Left $\mathcal{A}$-linear map $\mathcal{A}//\mathcal{A}_1 \to \mathcal{A}//E_1$ induced by
right multiplication by $\mathrm{Sq}^2$, corresponding to $H^*(\Sigma^2 bo) \to H^*(bu)$. -/
def mulSq2Map : a1Quot →ₗ[ModTwoSteenrodAlgebra] e1Quot :=
  steenrodHopfQuotDescend (steenrodHopfQuotMap steenrodSubalgE1 (steenrodSqGen 2))
    fun _ hb hbAug ↦ by
      rw [← map_smul, smul_eq_mul, steenrodHopfQuotMap_eq_zero_iff]
      exact mul_sq2_mem_leftAugIdeal_e1 (mem_steenrodLeftAugIdeal_of_mem hb hbAug)

/-- Evaluation of `mulSq2Map` on quotient classes `[θ]`. -/
@[simp, grind =]
theorem mulSq2Map_mk (θ : ModTwoSteenrodAlgebra) :
    mulSq2Map (steenrodHopfQuotMap (steenrodSubalgAn 1) θ) =
      steenrodHopfQuotMap steenrodSubalgE1 (θ * steenrodSqGen 2) := by
  rw [mulSq2Map, steenrodHopfQuotDescend_mk, ← map_smul, smul_eq_mul]

/-- Canonical $\mathcal{A}$-linear surjection $\mathcal{A}//E_1 \twoheadrightarrow
\mathcal{A}//\mathcal{A}_1$ induced by $E_1 \subseteq \mathcal{A}_1$, corresponding to
$H^*(bu) \twoheadrightarrow H^*(bo)$. -/
def buToBoProj : e1Quot →ₗ[ModTwoSteenrodAlgebra] a1Quot :=
  steenrodHopfQuotDescend (steenrodHopfQuotMap (steenrodSubalgAn 1) 1) fun _ hb hbAug ↦ by
    rw [← map_smul, smul_eq_mul, mul_one, steenrodHopfQuotMap_eq_zero_iff]
    exact mem_steenrodLeftAugIdeal_of_mem (steenrodSubalgE1_le_an_one hb) hbAug

/-- Evaluation of `buToBoProj` on quotient classes `[θ]`. -/
@[simp, grind =]
theorem buToBoProj_mk (θ : ModTwoSteenrodAlgebra) :
    buToBoProj (steenrodHopfQuotMap steenrodSubalgE1 θ) =
      steenrodHopfQuotMap (steenrodSubalgAn 1) θ := by
  rw [buToBoProj, steenrodHopfQuotDescend_mk, ← map_smul, smul_eq_mul, mul_one]

/-- Image of a $H^*(bo)$ basis element under `mulSq2Map` is the $H^*(bu)$ basis element indexed by
`appendTwoAdmissible`. -/
theorem mulSq2Map_boBasis (I : boIndex) :
    mulSq2Map (boBasis I) =
      steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord (appendTwoAdmissible I.2).1) := by
  rw [boBasis_apply, mulSq2Map_mk, appendTwoAdmissible_val, steenrodWord_append,
    steenrodWord_singleton]

/-! ### Part 2: Exactness of $0 \to \Sigma^2 H^*(bo) \to H^*(bu) \to H^*(bo) \to 0$ -/

/-- `mulSq2Map` is injective, as it sends the `ZMod 2`-basis `boBasis` of `a1Quot` to a subfamily
of the linearly independent family `buBasis_linearIndependent` in `e1Quot`. -/
theorem mulSq2Map_injective : Function.Injective mulSq2Map := by
  let ι : boIndex → buIndex := fun I ↦
    ⟨appendTwoAdmissible I.2, buBasisPred_appendTwoAdmissible I.2⟩
  have hι_inj : Function.Injective ι := fun I J hIJ ↦ by
    have hlist : I.1.1 ++ [2] = J.1.1 ++ [2] := by
      simpa [ι, appendTwoAdmissible_val] using congrArg (fun K : buIndex ↦ K.1.1) hIJ
    exact Subtype.ext (Subtype.ext (List.append_inj_left' hlist rfl))
  have hli : LinearIndependent (ZMod 2) (fun I : boIndex ↦ mulSq2Map (boBasis I)) := by
    have hfun : (fun I : boIndex ↦ mulSq2Map (boBasis I)) =
        (fun K : buIndex ↦ steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord K.1.1)) ∘ ι :=
      funext fun I ↦ mulSq2Map_boBasis I
    rw [hfun]
    exact buBasis_linearIndependent.comp ι hι_inj
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hrepr : x = ∑ I ∈ (boBasis.repr x).support, (boBasis.repr x I) • boBasis I := by
    have h := boBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at h
    exact h.symm
  have hsum : ∑ I ∈ (boBasis.repr x).support, (boBasis.repr x I) • mulSq2Map (boBasis I) = 0 := by
    have h0 := congrArg mulSq2Map hrepr
    rw [hx, map_sum] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [LinearMap.map_smul_of_tower]
  have hcoeff : ∀ I ∈ (boBasis.repr x).support, boBasis.repr x I = 0 :=
    (linearIndependent_iff'.mp hli) _ _ hsum
  have hx0 : boBasis.repr x = 0 := Finsupp.ext fun I ↦
    if hI : I ∈ (boBasis.repr x).support then hcoeff I hI else Finsupp.notMem_support_iff.mp hI
  rw [hrepr, hx0, Finsupp.support_zero, Finset.sum_empty]

/-- `buToBoProj` is surjective. -/
theorem buToBoProj_surjective : Function.Surjective buToBoProj := fun y ↦ by
  obtain ⟨θ, rfl⟩ := steenrodHopfQuotMap_surjective (steenrodSubalgAn 1) y
  exact ⟨steenrodHopfQuotMap steenrodSubalgE1 θ, buToBoProj_mk θ⟩

/-- Exactness in submodule form: `LinearMap.range mulSq2Map = LinearMap.ker buToBoProj`. -/
theorem range_mulSq2Map_eq_ker_buToBoProj :
    LinearMap.range mulSq2Map = LinearMap.ker buToBoProj := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨θ, rfl⟩ := steenrodHopfQuotMap_surjective (steenrodSubalgAn 1) y
    rw [LinearMap.mem_ker, mulSq2Map_mk, buToBoProj_mk]
    simpa using steenrodHopfQuotMap_mul_two_pow_eq_zero (k := 1) (n := 1) le_rfl θ
  · intro x hx
    obtain ⟨θ, rfl⟩ := steenrodHopfQuotMap_surjective steenrodSubalgE1 x
    rw [LinearMap.mem_ker, buToBoProj_mk, steenrodHopfQuotMap_eq_zero_iff,
      steenrodLeftAugIdeal_an_eq_span 1] at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k, rfl⟩ := hu
      fin_cases k
      · simp only [pow_zero]
        have h0 : steenrodHopfQuotMap steenrodSubalgE1 (steenrodSqGen 1) = 0 := by
          rw [← steenrodQ0_def, steenrodHopfQuotMap_eq_zero_iff, steenrodLeftAugIdeal_e1_eq_span]
          exact Submodule.subset_span (Set.mem_insert _ _)
        rw [h0]
        exact Submodule.zero_mem _
      · simp only [pow_one]
        refine ⟨steenrodHopfQuotMap (steenrodSubalgAn 1) 1, ?_⟩
        rw [mulSq2Map_mk, one_mul]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul a _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ a h1

/-- Function-exactness of `(mulSq2Map, buToBoProj)`. -/
theorem exact_mulSq2Map_buToBoProj : Function.Exact mulSq2Map buToBoProj :=
  LinearMap.exact_iff.mpr range_mulSq2Map_eq_ker_buToBoProj.symm

/-- Short exactness of
$0 \to \Sigma^2(\mathcal{A}//\mathcal{A}_1) \to \mathcal{A}//E_1 \to \mathcal{A}//\mathcal{A}_1
\to 0$ as `ZMod 2`-vector spaces. -/
theorem bo_bu_bo_exact :
    IsShortExactLinear (mulSq2Map.restrictScalars (ZMod 2))
      (buToBoProj.restrictScalars (ZMod 2)) :=
  ⟨mulSq2Map_injective, buToBoProj_surjective, exact_mulSq2Map_buToBoProj⟩

/-- Short exactness of
$0 \to \Sigma^2(\mathcal{A}//\mathcal{A}_1) \to \mathcal{A}//E_1 \to \mathcal{A}//\mathcal{A}_1
\to 0$ as left `ModTwoSteenrodAlgebra`-modules. -/
theorem bo_bu_bo_exact_steenrod : IsShortExactLinear mulSq2Map buToBoProj :=
  ⟨mulSq2Map_injective, buToBoProj_surjective, exact_mulSq2Map_buToBoProj⟩

/-! ### Part 3: Spanning, Basis for $H^*(bu)$, and Unified Theorem `main` -/

/-- Spanning of $H^*(bu) = \mathcal{A}//E_1$ by the Davis–Wilson basis elements indexed by
`buIndex`, deduced from `bo_bu_bo_exact` and `boBasis_span_eq_top`. -/
theorem buBasis_span_eq_top :
    Submodule.span (ZMod 2)
      (Set.range fun I : buIndex ↦
        steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) = ⊤ := by
  let S : Submodule (ZMod 2) e1Quot := Submodule.span (ZMod 2)
    (Set.range fun I : buIndex ↦ steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1))
  have hlift : ∀ u : a1Quot, ∃ y ∈ S, buToBoProj y = u := by
    intro u
    have hu : u ∈ Submodule.span (ZMod 2)
        (Set.range fun I : boIndex ↦
          steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) := by
      rw [boBasis_span_eq_top]; trivial
    induction hu using Submodule.span_induction with
    | mem _ hI =>
      obtain ⟨I, rfl⟩ := hI
      exact ⟨steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1),
        Submodule.subset_span ⟨⟨I.1, I.2.to_buBasisPred⟩, rfl⟩, buToBoProj_mk _⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨y₁, hy₁, hby₁⟩ := h1
      obtain ⟨y₂, hy₂, hby₂⟩ := h2
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, hby₁, hby₂]⟩
    | smul c _ _ h1 =>
      obtain ⟨y, hy, hby⟩ := h1
      exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [LinearMap.map_smul_of_tower, hby]⟩
  have hmul : ∀ z : a1Quot, mulSq2Map z ∈ S := by
    intro z
    have hz : z ∈ Submodule.span (ZMod 2)
        (Set.range fun I : boIndex ↦
          steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) := by
      rw [boBasis_span_eq_top]; trivial
    induction hz using Submodule.span_induction with
    | mem _ hI =>
      obtain ⟨I, rfl⟩ := hI
      rw [mulSq2Map_mk, ← steenrodWord_singleton 2, ← steenrodWord_append,
        ← appendTwoAdmissible_val I.2]
      exact Submodule.subset_span
        ⟨⟨appendTwoAdmissible I.2, buBasisPred_appendTwoAdmissible I.2⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c h1
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, hyS, hby⟩ := hlift (buToBoProj x)
  have hker : (buToBoProj.restrictScalars (ZMod 2)) (x - y) = 0 := by
    change buToBoProj (x - y) = 0
    rw [map_sub, hby, sub_self]
  obtain ⟨z, hz⟩ := (bo_bu_bo_exact.exact (x - y)).mp hker
  have hxy : x - y ∈ S := hz ▸ hmul z
  have hadd : (x - y) + y ∈ S := Submodule.add_mem _ hxy hyS
  rwa [sub_add_cancel] at hadd

/-- The Davis–Wilson admissible basis of $H^*(bu) = \mathcal{A}//E_1$ over `ZMod 2`. -/
def buBasis : Module.Basis buIndex (ZMod 2) e1Quot :=
  Module.Basis.mk buBasis_linearIndependent (le_of_eq buBasis_span_eq_top.symm)

/-- Basis vector evaluation `buBasis I = [Sq^I]`. -/
@[simp, grind =]
theorem buBasis_apply (I : buIndex) :
    buBasis I = steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1) := by
  simp [buBasis]

/-- The cyclic Thom module map `buToBSpincThom : e1Quot →ₗ[ModTwoSteenrodAlgebra] bspincThom` is
injective, because the `ZMod 2`-basis `buBasis` of `e1Quot` maps to a linearly independent family
in `bspincThom`. -/
theorem buToBSpincThom_injective : Function.Injective buToBSpincThom := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hrepr : x = ∑ I ∈ (buBasis.repr x).support, (buBasis.repr x I) • buBasis I := by
    have h := buBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at h
    exact h.symm
  have hsum : ∑ I ∈ (buBasis.repr x).support,
      (buBasis.repr x I) •
        buToBSpincThom (steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) = 0 := by
    have h0 := congrArg buToBSpincThom hrepr
    rw [hx, map_sum] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [LinearMap.map_smul_of_tower, buBasis_apply]
  have hcoeff : ∀ I ∈ (buBasis.repr x).support, buBasis.repr x I = 0 :=
    (linearIndependent_iff'.mp linearIndependent_buToBSpincThom) _ _ hsum
  have hx0 : buBasis.repr x = 0 := Finsupp.ext fun I ↦
    if hI : I ∈ (buBasis.repr x).support then hcoeff I hI else Finsupp.notMem_support_iff.mp hI
  rw [hrepr, hx0, Finsupp.support_zero, Finset.sum_empty]

/-- Cyclic-module isomorphism identifying $\mathcal{A}//E_1$ as a left $\mathcal{A}$-module with
the cyclic submodule $U \cdot \mathcal{A} \subseteq U \cdot H^*(BSpin^c)$ generated by
`bspincThomClass`. -/
def bu_cyclic_equiv :
    e1Quot ≃ₗ[ModTwoSteenrodAlgebra] LinearMap.range buToBSpincThom :=
  LinearEquiv.ofInjective buToBSpincThom buToBSpincThom_injective

/-- Evaluation of `bu_cyclic_equiv` coerced into `bspincThom`. -/
@[simp, grind =]
theorem bu_cyclic_equiv_apply (x : e1Quot) :
    (bu_cyclic_equiv x : bspincThom) = buToBSpincThom x := by
  rw [bu_cyclic_equiv, LinearEquiv.ofInjective_apply]

/-- **Theorem `main` for $H^*(bu)$**: the admissible Steenrod words `Sq^I` indexed by `buIndex`
(no entry `2^n + 1` for `n ≥ 1`, final entry `≥ 2`) form a `ZMod 2`-basis of
$H^*(bu) = \mathcal{A}//E_1$. -/
theorem theorem_bu_main :
    LinearIndependent (ZMod 2)
      (fun I : buIndex ↦ steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range fun I : buIndex ↦
        steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) = ⊤ :=
  ⟨buBasis_linearIndependent, buBasis_span_eq_top⟩

/-- **Unified Theorem `main`**:
1. A `ZMod 2`-basis for $H^*(bo) = \mathcal{A}//\mathcal{A}_1$ is given by all admissible `Sq^I`
   with no entry `2^n + 1` ($n \ge 1$) and final entry $\ge 4$ (`boIndex`).
2. A `ZMod 2`-basis for $H^*(bu) = \mathcal{A}//E_1$ is given by all admissible `Sq^I`
   with no entry `2^n + 1` ($n \ge 1$) and final entry $\ge 2$ (`buIndex`). -/
theorem theorem_main :
    (LinearIndependent (ZMod 2)
      (fun I : boIndex ↦
        steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range fun I : boIndex ↦
        steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) = ⊤) ∧
    (LinearIndependent (ZMod 2)
      (fun I : buIndex ↦
        steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range fun I : buIndex ↦
        steenrodHopfQuotMap steenrodSubalgE1 (steenrodWord I.1.1)) = ⊤) :=
  ⟨theorem_bo_main, theorem_bu_main⟩

end Papers.arxiv_2401_06615
