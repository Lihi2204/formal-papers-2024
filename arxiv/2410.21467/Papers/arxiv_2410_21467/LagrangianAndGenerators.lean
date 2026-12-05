module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21467.LagrangianConvexHull

/-!
# Subadditive Duality, Value Functions, and Strong Generator Duality

Formalization of Section 2.2 of *Generator Subadditive Functions for Mixed-Integer Programs*
(`arXiv:2410.21467`):

1. **Invariance of the subadditive dual under choice of integral generating set**:
   `isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet`.
2. **Subadditive weak duality**: `subadditive_weak_duality` and
   `subadditiveDualOptVal_le_primalOptVal`.
3. **Value-function optimality on `OmegaEq`** (`main.tex:603-605`): `valueFunReal` and
   `valueFunReal_optimal_on_OmegaEq`.
4. **Dual feasibility of well-defined generator functions**:
   `IsWellDefinedGenerator.isSubadditiveDualFeasible`.
5. **Strong subadditive duality via generator functions**: `conicReprProj`, `conicReprPrimalOptVal`,
   `IsConicReprDualFeasible`, `IsStrongConicReprDual`, `conicReprDual_weak_duality`,
   `strong_duality_via_generator`, and concrete intended-domain instantiation
   `strong_duality_via_generator_unit_example`.

## Main declarations

- `isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet`, `subadditive_weak_duality`,
  `subadditiveDualOptVal_le_primalOptVal`.
- `valueFunReal`, `valueFunReal_optimal_on_OmegaEq`.
- `IsWellDefinedGenerator.isSubadditiveDualFeasible`.
- `conicReprProj`, `conicReprPrimalOptVal`, `IsConicReprDualFeasible`, `IsStrongConicReprDual`,
  `conicReprDual_weak_duality`, `strong_duality_via_generator`,
  `strong_duality_via_generator_unit_example`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2410.21467`, Section 2.2):
- `\label{lem:IntGenSet-indifferent}` (lines 575–590):
  `isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet`.
- `\label{prop:weakDual}` (lines 594–599): `subadditive_weak_duality`,
  `subadditiveDualOptVal_le_primalOptVal`.
- Value function $\nu_{\mathcal{M}}$ on $\mathcal{D} = \Omega$ (lines 603–605):
  `valueFunReal`, `valueFunReal_optimal_on_OmegaEq`.
- `\label{prop:generator}` (lines 626–654): `IsWellDefinedGenerator.isSubadditiveDualFeasible`.
- `\label{thm:strong+generator}`, `\label{eq:IP with valid conic repr}` (lines 665–725):
  `conicReprProj`, `conicReprPrimalOptVal`, `IsConicReprDualFeasible`, `IsStrongConicReprDual`,
  `conicReprDual_weak_duality`, `strong_duality_via_generator`,
  `strong_duality_via_generator_unit_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21467

open Matrix

/-! ### 1. Generating-set invariance, Proposition 4, value function, and Proposition 5 -/

section SubadditiveAndGenerators

variable {m n₁ n₂ : ℕ}

private lemma IsSubadditiveDualFeasible.le_primalObj_of_mem_monoid
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → ℝ}
    (hf : IsSubadditiveDualFeasible A G c d I D f)
    (hΩ : OmegaEq A G M ⊆ D) (hI : IsIntegralGeneratingSet M I)
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hp : p ∈ M) :
    f (constraintMap A G p) ≤ primalObj c d p := by
  have hcl : ∀ q ∈ AddSubmonoid.closure I, f (constraintMap A G q) ≤ primalObj c d q := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem q hq => exact hf.2.2 q hq
    | zero => rw [constraintMap_zero, primalObj_zero, hf.2.1]
    | add q₁ q₂ hq₁ hq₂ ih₁ ih₂ =>
      have hq₁M : q₁ ∈ M := hI.2 ▸ hq₁
      have hq₂M : q₂ ∈ M := hI.2 ▸ hq₂
      have hq₁₂M : q₁ + q₂ ∈ M := M.add_mem hq₁M hq₂M
      have h1D : constraintMap A G q₁ ∈ D := hΩ ⟨q₁, hq₁M, rfl⟩
      have h2D : constraintMap A G q₂ ∈ D := hΩ ⟨q₂, hq₂M, rfl⟩
      have h12D : constraintMap A G q₁ + constraintMap A G q₂ ∈ D := by
        rw [← constraintMap_add]; exact hΩ ⟨q₁ + q₂, hq₁₂M, rfl⟩
      rw [constraintMap_add, primalObj_add]
      exact (hf.1 _ h1D _ h2D h12D).trans (add_le_add ih₁ ih₂)
  exact hcl p (hI.2.symm ▸ hp)

/-- Lemma 2: when `OmegaEq A G M ⊆ D`, subadditive dual
feasibility is independent of the choice of integral generating set `I` of `M`. -/
theorem isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I I' : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    (hΩ : OmegaEq A G M ⊆ D)
    (hI : IsIntegralGeneratingSet M I) (hI' : IsIntegralGeneratingSet M I')
    (f : (Fin m → ℝ) → ℝ) :
    IsSubadditiveDualFeasible A G c d I D f ↔ IsSubadditiveDualFeasible A G c d I' D f :=
  ⟨fun hf ↦ ⟨hf.1, hf.2.1, fun _ hp' ↦ hf.le_primalObj_of_mem_monoid hΩ hI (hI'.1 hp')⟩,
   fun hf ↦ ⟨hf.1, hf.2.1, fun _ hp ↦ hf.le_primalObj_of_mem_monoid hΩ hI' (hI.1 hp)⟩⟩

/-- Proposition 4: for any primal feasible point `p` and any
subadditive dual feasible function `f`, `f b ≤ primalObj c d p`. -/
theorem subadditive_weak_duality
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hΩ : OmegaEq A G M ⊆ D) (hI : IsIntegralGeneratingSet M I)
    (hp : p ∈ primalFeasible A G b M) (hf : IsSubadditiveDualFeasible A G c d I D f) :
    f b ≤ primalObj c d p := by
  rw [← hp.2]
  exact hf.le_primalObj_of_mem_monoid hΩ hI hp.1

/-- Optimal-value form of Proposition 4:
`subadditiveDualOptVal A G b c d I D ≤ primalOptVal A G b c d M`. -/
theorem subadditiveDualOptVal_le_primalOptVal
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    (hΩ : OmegaEq A G M ⊆ D) (hI : IsIntegralGeneratingSet M I) :
    subadditiveDualOptVal A G b c d I D ≤ primalOptVal A G b c d M := by
  rw [subadditiveDualOptVal_def, primalOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨f, hf, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (subadditive_weak_duality hΩ hI hp hf)

/-- Real-valued primal value function $\nu_{\mathcal{M}}(\omega) = \inf \{ c^T x + d^T y :
A x + G y = \omega, (x, y) \in \mathcal{M} \}.\mathrm{toReal}$ (`main.tex:603-605`). -/
noncomputable def valueFunReal (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (ω : Fin m → ℝ) : ℝ :=
  (primalOptVal A G ω c d M).toReal

lemma valueFunReal_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (ω : Fin m → ℝ) :
    valueFunReal A G c d M ω = (primalOptVal A G ω c d M).toReal := by
  rfl

private lemma coe_valueFunReal_of_mem_OmegaEq
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    (hfin : ∀ ω ∈ OmegaEq A G M, primalOptVal A G ω c d M ≠ ⊥)
    {ω : Fin m → ℝ} (hω : ω ∈ OmegaEq A G M) :
    ((valueFunReal A G c d M ω : ℝ) : EReal) = primalOptVal A G ω c d M := by
  obtain ⟨p, hpM, rfl⟩ := hω
  have hntop : primalOptVal A G (constraintMap A G p) c d M ≠ ⊤ := by
    refine ne_of_lt (( ?_ : primalOptVal A G (constraintMap A G p) c d M ≤
      (primalObj c d p : EReal)).trans_lt (EReal.coe_lt_top _))
    rw [primalOptVal_def]
    exact sInf_le (Set.mem_image_of_mem _ ⟨hpM, rfl⟩)
  rw [valueFunReal_def]
  exact EReal.coe_toReal hntop (hfin _ ⟨p, hpM, rfl⟩)

/-- Value-function strong duality on `D = OmegaEq A G M` (`main.tex:603-605`): whenever
`primalOptVal A G ω c d M ≠ ⊥` for all `ω ∈ OmegaEq A G M` and `b ∈ OmegaEq A G M`,
`valueFunReal A G c d M` is subadditive dual feasible on `OmegaEq A G M` and attains
`primalOptVal A G b c d M = subadditiveDualOptVal A G b c d I (OmegaEq A G M)`. -/
theorem valueFunReal_optimal_on_OmegaEq
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} (hI : IsIntegralGeneratingSet M I)
    (hfin : ∀ ω ∈ OmegaEq A G M, primalOptVal A G ω c d M ≠ ⊥)
    (hb : (primalFeasible A G b M).Nonempty) :
    IsSubadditiveDualFeasible A G c d I (OmegaEq A G M) (valueFunReal A G c d M) ∧
      ((valueFunReal A G c d M b : ℝ) : EReal) = primalOptVal A G b c d M ∧
      subadditiveDualOptVal A G b c d I (OmegaEq A G M) = primalOptVal A G b c d M := by
  have hsub : IsSubadditiveOn (OmegaEq A G M) (valueFunReal A G c d M) := by
    intro ω₁ hω₁ ω₂ hω₂ hω₁₂
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, coe_valueFunReal_of_mem_OmegaEq hfin hω₁₂,
      coe_valueFunReal_of_mem_OmegaEq hfin hω₁, coe_valueFunReal_of_mem_OmegaEq hfin hω₂]
    refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    cases u using EReal.rec with
    | bot => exact absurd hu (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r =>
      set v₁ := valueFunReal A G c d M ω₁
      set v₂ := valueFunReal A G c d M ω₂
      have hr : v₁ + v₂ < r := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_add, coe_valueFunReal_of_mem_OmegaEq hfin hω₁,
          coe_valueFunReal_of_mem_OmegaEq hfin hω₂]
        exact hu
      set ε : ℝ := (r - (v₁ + v₂)) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hlt₁ : primalOptVal A G ω₁ c d M < ((v₁ + ε : ℝ) : EReal) := by
        rw [← coe_valueFunReal_of_mem_OmegaEq hfin hω₁, EReal.coe_lt_coe_iff]; linarith
      have hlt₂ : primalOptVal A G ω₂ c d M < ((v₂ + ε : ℝ) : EReal) := by
        rw [← coe_valueFunReal_of_mem_OmegaEq hfin hω₂, EReal.coe_lt_coe_iff]; linarith
      rw [primalOptVal_def] at hlt₁ hlt₂
      obtain ⟨_, ⟨p₁, ⟨hp₁M, hp₁eq⟩, rfl⟩, hp₁lt⟩ := (sInf_lt_iff).mp hlt₁
      obtain ⟨_, ⟨p₂, ⟨hp₂M, hp₂eq⟩, rfl⟩, hp₂lt⟩ := (sInf_lt_iff).mp hlt₂
      rw [EReal.coe_lt_coe_iff] at hp₁lt hp₂lt
      have hp₁₂ : p₁ + p₂ ∈ primalFeasible A G (ω₁ + ω₂) M :=
        ⟨M.add_mem hp₁M hp₂M, by rw [constraintMap_add, hp₁eq, hp₂eq]⟩
      rw [primalOptVal_def]
      refine (sInf_le (Set.mem_image_of_mem _ hp₁₂)).trans ?_
      rw [EReal.coe_le_coe_iff, primalObj_add]
      dsimp [ε] at hp₁lt hp₂lt
      linarith
  have hmonoid : ∀ p ∈ M, valueFunReal A G c d M (constraintMap A G p) ≤ primalObj c d p := by
    intro p hpM
    rw [← EReal.coe_le_coe_iff, coe_valueFunReal_of_mem_OmegaEq hfin ⟨p, hpM, rfl⟩,
      primalOptVal_def]
    exact sInf_le (Set.mem_image_of_mem _ ⟨hpM, rfl⟩)
  have h0_mem : (0 : Fin m → ℝ) ∈ OmegaEq A G M := ⟨0, M.zero_mem, constraintMap_zero A G⟩
  have hzero : valueFunReal A G c d M 0 = 0 :=
    le_antisymm (by simpa only [constraintMap_zero, primalObj_zero] using hmonoid 0 M.zero_mem)
      (hsub.zero_le_zero h0_mem)
  have hfeas_dual : IsSubadditiveDualFeasible A G c d I (OmegaEq A G M) (valueFunReal A G c d M) :=
    ⟨hsub, hzero, fun _ hpI ↦ hmonoid _ (hI.1 hpI)⟩
  obtain ⟨p₀, hp₀M, hp₀eq⟩ := hb
  have hb_eq := coe_valueFunReal_of_mem_OmegaEq hfin ⟨p₀, hp₀M, hp₀eq⟩
  refine ⟨hfeas_dual, hb_eq,
    le_antisymm (subadditiveDualOptVal_le_primalOptVal Set.Subset.rfl hI) ?_⟩
  rw [← hb_eq, subadditiveDualOptVal_def]
  exact le_sSup (Set.mem_image_of_mem _ hfeas_dual)

private lemma IsWellDefinedGenerator.sup_innerObj_eq_coe
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α) {ω : Fin m → ℝ} (hω : ω ∈ OmegaLe A G M) :
    let S := (fun p ↦ ((genInnerObj A G c d α p : ℝ) : EReal)) '' sliceLe A G M ω
    sSup S = ((sSup S).toReal : EReal) ∧
      generatorReal A G c d M α ω = dotProduct α ω - (sSup S).toReal := by
  intro S
  obtain ⟨hnbot, hntop⟩ := hwd ω hω
  rw [generatorFun_def] at hnbot hntop
  simp only [← genInnerObj_def] at hnbot hntop
  have hs_ntop : sSup S ≠ ⊤ := by
    intro htop; apply hnbot
    change ((dotProduct α ω : ℝ) : EReal) - sSup S = ⊥
    rw [htop, EReal.sub_top]
  obtain ⟨p₀, hp₀M, hp₀le⟩ := hω
  have hs_nbot : sSup S ≠ ⊥ := by
    have hlt : (⊥ : EReal) < sSup S :=
      (EReal.bot_lt_coe _).trans_le (le_sSup (Set.mem_image_of_mem _ ⟨hp₀M, hp₀le⟩))
    exact hlt.ne'
  have hcoe : sSup S = ((sSup S).toReal : EReal) := (EReal.coe_toReal hs_ntop hs_nbot).symm
  refine ⟨hcoe, ?_⟩
  rw [generatorReal_def, generatorFun_def]
  simp only [← genInnerObj_def]
  change (((dotProduct α ω : ℝ) : EReal) - sSup S).toReal = dotProduct α ω - (sSup S).toReal
  conv_lhs => rw [hcoe]
  rw [← EReal.coe_sub, EReal.toReal_coe]

/-- Proposition 5: if `generatorFun A G c d M α` is finite-valued on
`OmegaLe A G M`, then `generatorReal A G c d M α` is subadditive dual feasible on
`D = OmegaLe A G M`. -/
theorem IsWellDefinedGenerator.isSubadditiveDualFeasible
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator A G c d M α)
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} (hI : IsIntegralGeneratingSet M I) :
    IsSubadditiveDualFeasible A G c d I (OmegaLe A G M) (generatorReal A G c d M α) := by
  have hsub : IsSubadditiveOn (OmegaLe A G M) (generatorReal A G c d M α) := by
    intro ω₁ hω₁ ω₂ hω₂ hω₁₂
    obtain ⟨hcoe₁, heq₁⟩ := hwd.sup_innerObj_eq_coe hω₁
    obtain ⟨hcoe₂, heq₂⟩ := hwd.sup_innerObj_eq_coe hω₂
    obtain ⟨hcoe₁₂, heq₁₂⟩ := hwd.sup_innerObj_eq_coe hω₁₂
    set s₁ := (sSup ((fun p ↦ ((genInnerObj A G c d α p : ℝ) : EReal)) ''
      sliceLe A G M ω₁)).toReal
    set s₂ := (sSup ((fun p ↦ ((genInnerObj A G c d α p : ℝ) : EReal)) ''
      sliceLe A G M ω₂)).toReal
    set s₁₂ := (sSup ((fun p ↦ ((genInnerObj A G c d α p : ℝ) : EReal)) ''
      sliceLe A G M (ω₁ + ω₂))).toReal
    have hs_le : s₁ + s₂ ≤ s₁₂ := by
      rw [← le_sub_iff_add_le, ← EReal.coe_le_coe_iff, ← hcoe₁]
      refine sSup_le ?_
      rintro _ ⟨p₁, hp₁, rfl⟩
      rw [EReal.coe_le_coe_iff, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
        ← EReal.coe_le_coe_iff, ← hcoe₂]
      refine sSup_le ?_
      rintro _ ⟨p₂, hp₂, rfl⟩
      rw [EReal.coe_le_coe_iff, le_sub_iff_add_le, ← genInnerObj_add, ← EReal.coe_le_coe_iff,
        ← hcoe₁₂]
      exact le_sSup ⟨p₁ + p₂, add_mem_sliceLe hp₁ hp₂, by simp [genInnerObj_add, add_comm]⟩
    rw [heq₁, heq₂, heq₁₂, dotProduct_add]; linarith
  have hmonoid : ∀ p ∈ M,
      generatorReal A G c d M α (constraintMap A G p) ≤ primalObj c d p := by
    intro p hpM
    have hω : constraintMap A G p ∈ OmegaLe A G M := ⟨p, hpM, le_rfl⟩
    obtain ⟨hcoe, heq⟩ := hwd.sup_innerObj_eq_coe hω
    have hle : genInnerObj A G c d α p ≤
        (sSup ((fun q ↦ ((genInnerObj A G c d α q : ℝ) : EReal)) ''
          sliceLe A G M (constraintMap A G p))).toReal := by
      rw [← EReal.coe_le_coe_iff, ← hcoe]
      exact le_sSup (Set.mem_image_of_mem _ ⟨hpM, le_rfl⟩)
    rw [heq, ← dotProduct_sub_genInnerObj_eq_primalObj A G c d α p]; linarith
  have hzero : generatorReal A G c d M α 0 = 0 := by
    have hle0 : generatorReal A G c d M α 0 ≤ 0 := by
      simpa only [constraintMap_zero, primalObj_zero] using hmonoid 0 M.zero_mem
    exact le_antisymm hle0 (hsub.zero_le_zero (zero_mem_OmegaLe A G M))
  exact ⟨hsub, hzero, fun _ hpI ↦ hmonoid _ (hI.1 hpI)⟩

end SubadditiveAndGenerators

/-! ### 2. Theorem 2: Strong subadditive duality via generator functions -/

section StrongGeneratorDuality

/-- Projected conic representation set
`{(x, y) ∈ ℝ^{n₁} × ℝ^{n₂} | ∃ w ∈ ℝ^{n₃}, Π x + Φ y + Ψ w ⪰_C π}` (`main.tex:667`). -/
def conicReprProj {n₁ n₂ n₃ k : ℕ}
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | ∃ w : Fin n₃ → ℝ, conicGe C (toEucl (Pi *ᵥ z.1 + Phi *ᵥ z.2 + Psi *ᵥ w)) (toEucl pi)}

lemma conicReprProj_def {n₁ n₂ n₃ k : ℕ}
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) :
    conicReprProj Pi Phi Psi pi C =
      {z | ∃ w : Fin n₃ → ℝ, conicGe C (toEucl (Pi *ᵥ z.1 + Phi *ᵥ z.2 + Psi *ᵥ w)) (toEucl pi)} :=
  by rfl

@[simp, grind =] lemma mem_conicReprProj_iff {n₁ n₂ n₃ k : ℕ}
    {Pi : Matrix (Fin k) (Fin n₁) ℝ} {Phi : Matrix (Fin k) (Fin n₂) ℝ}
    {Psi : Matrix (Fin k) (Fin n₃) ℝ} {pi : Fin k → ℝ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ conicReprProj Pi Phi Psi pi C ↔
      ∃ w : Fin n₃ → ℝ, conicGe C (toEucl (Pi *ᵥ z.1 + Phi *ᵥ z.2 + Psi *ᵥ w)) (toEucl pi) := by
  rfl

/-- Primal optimal value $\inf \{ c^T x + d^T y : A x + G y = b, \Pi x + \Phi y + \Psi w \succeq_C
\pi \}$ of the continuous conic program (`\label{eq:IP with valid conic repr}`,
`main.tex:685-687`). -/
noncomputable def conicReprPrimalOptVal {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) : EReal :=
  sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) ''
    {z ∈ conicReprProj Pi Phi Psi pi C | A *ᵥ z.1 + G *ᵥ z.2 = b})

lemma conicReprPrimalOptVal_def {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) :
    conicReprPrimalOptVal A G b c d Pi Phi Psi pi C =
      sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
          ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) ''
        {z ∈ conicReprProj Pi Phi Psi pi C | A *ᵥ z.1 + G *ᵥ z.2 = b}) := by
  rfl

/-- Conic dual feasibility for `\eqref{eq:IP with valid conic repr}` (`main.tex:700-705`):
$\gamma \in C^*$, $A^T \alpha + \Pi^T \gamma = c$, $G^T \alpha + \Phi^T \gamma = d$, and
$\Psi^T \gamma = 0$. -/
def IsConicReprDualFeasible {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k)))
    (α : Fin m → ℝ) (γ : Fin k → ℝ) : Prop :=
  toEucl γ ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin k))) ∧
    Aᵀ *ᵥ α + Piᵀ *ᵥ γ = c ∧ Gᵀ *ᵥ α + Phiᵀ *ᵥ γ = d ∧ Psiᵀ *ᵥ γ = 0

lemma isConicReprDualFeasible_def {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k)))
    (α : Fin m → ℝ) (γ : Fin k → ℝ) :
    IsConicReprDualFeasible A G c d Pi Phi Psi C α γ =
      (toEucl γ ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin k))) ∧
        Aᵀ *ᵥ α + Piᵀ *ᵥ γ = c ∧ Gᵀ *ᵥ α + Phiᵀ *ᵥ γ = d ∧ Psiᵀ *ᵥ γ = 0) := by
  rfl

@[simp, grind =] lemma isConicReprDualFeasible_iff {m n₁ n₂ n₃ k : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {Pi : Matrix (Fin k) (Fin n₁) ℝ} {Phi : Matrix (Fin k) (Fin n₂) ℝ}
    {Psi : Matrix (Fin k) (Fin n₃) ℝ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))}
    {α : Fin m → ℝ} {γ : Fin k → ℝ} :
    IsConicReprDualFeasible A G c d Pi Phi Psi C α γ ↔
      toEucl γ ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin k))) ∧
        Aᵀ *ᵥ α + Piᵀ *ᵥ γ = c ∧ Gᵀ *ᵥ α + Phiᵀ *ᵥ γ = d ∧ Psiᵀ *ᵥ γ = 0 := by
  rfl

/-- Weak conic duality for `\eqref{eq:IP with valid conic repr}`: every conic dual feasible pair
`(α, γ)` satisfies `bᵀ α + πᵀ γ ≤ conicReprPrimalOptVal`. -/
theorem conicReprDual_weak_duality {m n₁ n₂ n₃ k : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {Pi : Matrix (Fin k) (Fin n₁) ℝ} {Phi : Matrix (Fin k) (Fin n₂) ℝ}
    {Psi : Matrix (Fin k) (Fin n₃) ℝ} {pi : Fin k → ℝ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))}
    {α : Fin m → ℝ} {γ : Fin k → ℝ}
    (hdual : IsConicReprDualFeasible A G c d Pi Phi Psi C α γ) :
    ((dotProduct b α + dotProduct pi γ : ℝ) : EReal) ≤
      conicReprPrimalOptVal A G b c d Pi Phi Psi pi C := by
  rw [isConicReprDualFeasible_iff] at hdual
  rcases hdual with ⟨hγ, hc, hd, hPsi⟩
  rw [conicReprPrimalOptVal_def]
  refine le_sInf ?_
  rintro _ ⟨z, ⟨⟨w, hwC⟩, hzb⟩, rfl⟩
  rw [conicGe_iff, ← toEucl_sub] at hwC
  have hinner : 0 ≤ inner ℝ (toEucl (Pi *ᵥ z.1 + Phi *ᵥ z.2 + Psi *ᵥ w - pi)) (toEucl γ) :=
    ProperCone.mem_innerDual.mp hγ hwC
  rw [inner_toEucl_eq_dotProduct, sub_dotProduct, add_dotProduct, add_dotProduct,
    dotProduct_comm (Pi *ᵥ z.1) γ, dotProduct_comm (Phi *ᵥ z.2) γ, dotProduct_comm (Psi *ᵥ w) γ,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsi, zero_dotProduct, add_zero] at hinner
  have hc' : dotProduct (Piᵀ *ᵥ γ) z.1 = dotProduct c z.1 - dotProduct (Aᵀ *ᵥ α) z.1 := by
    rw [← hc, add_dotProduct]; ring
  have hd' : dotProduct (Phiᵀ *ᵥ γ) z.2 = dotProduct d z.2 - dotProduct (Gᵀ *ᵥ α) z.2 := by
    rw [← hd, add_dotProduct]; ring
  have hb' : dotProduct b α = dotProduct (Aᵀ *ᵥ α) z.1 + dotProduct (Gᵀ *ᵥ α) z.2 := by
    rw [← hzb, add_dotProduct, dotProduct_comm (A *ᵥ z.1) α, dotProduct_comm (G *ᵥ z.2) α,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [EReal.coe_le_coe_iff]; linarith

/-- Strong conic duality for `\eqref{eq:IP with valid conic repr}` (`main.tex:668-707`): there
exists an optimal conic dual pair `(α₀, γ₀)` attaining `conicReprPrimalOptVal`. -/
def IsStrongConicReprDual {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) : Prop :=
  ∃ α₀ : Fin m → ℝ, ∃ γ₀ : Fin k → ℝ,
    IsConicReprDualFeasible A G c d Pi Phi Psi C α₀ γ₀ ∧
      ((dotProduct b α₀ + dotProduct pi γ₀ : ℝ) : EReal) =
        conicReprPrimalOptVal A G b c d Pi Phi Psi pi C

lemma isStrongConicReprDual_def {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))) :
    IsStrongConicReprDual A G b c d Pi Phi Psi pi C =
      ∃ α₀ : Fin m → ℝ, ∃ γ₀ : Fin k → ℝ,
        IsConicReprDualFeasible A G c d Pi Phi Psi C α₀ γ₀ ∧
          ((dotProduct b α₀ + dotProduct pi γ₀ : ℝ) : EReal) =
            conicReprPrimalOptVal A G b c d Pi Phi Psi pi C := by
  rfl

@[simp, grind =] lemma isStrongConicReprDual_iff {m n₁ n₂ n₃ k : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {Pi : Matrix (Fin k) (Fin n₁) ℝ} {Phi : Matrix (Fin k) (Fin n₂) ℝ}
    {Psi : Matrix (Fin k) (Fin n₃) ℝ} {pi : Fin k → ℝ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin k))} :
    IsStrongConicReprDual A G b c d Pi Phi Psi pi C ↔
      ∃ α₀ : Fin m → ℝ, ∃ γ₀ : Fin k → ℝ,
        IsConicReprDualFeasible A G c d Pi Phi Psi C α₀ γ₀ ∧
          ((dotProduct b α₀ + dotProduct pi γ₀ : ℝ) : EReal) =
            conicReprPrimalOptVal A G b c d Pi Phi Psi pi C := by
  rfl

/-- Theorem 2 (`\label{thm:strong+generator}`, `main.tex:665-725`): consider a feasible MIP
(`hfeas`) such that `F_α : Ω^≤ → ℝ` is well-defined (`hwd`), `conv(M^≤(b))` admits a conic
representation `conicReprProj Pi Phi Psi pi C` (`hrepr`), and the conic dual of
`\eqref{eq:IP with valid conic repr}` is a strong dual (`hsd`). Then there exists `α₀ ∈ ℝ^m` such
that `generatorReal A G c d M α₀` is well-defined, subadditive dual feasible on `D = OmegaLe A G M`,
and optimal for the subadditive dual. -/
theorem strong_duality_via_generator {m n₁ n₂ n₃ k : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))
    (Pi : Matrix (Fin k) (Fin n₁) ℝ) (Phi : Matrix (Fin k) (Fin n₂) ℝ)
    (Psi : Matrix (Fin k) (Fin n₃) ℝ) (pi : Fin k → ℝ)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin k)))
    (hfeas : (primalFeasible A G b M).Nonempty)
    (hwd : ∀ α', IsWellDefinedGenerator A G c d M α')
    (hrepr : convexHull ℝ (embedPoint '' sliceLe A G M b) = conicReprProj Pi Phi Psi pi C)
    (hsd : IsStrongConicReprDual A G b c d Pi Phi Psi pi C)
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} (hI : IsIntegralGeneratingSet M I) :
    ∃ α₀ : Fin m → ℝ,
      IsWellDefinedGenerator A G c d M α₀ ∧
      IsSubadditiveDualFeasible A G c d I (OmegaLe A G M) (generatorReal A G c d M α₀) ∧
      ((generatorReal A G c d M α₀ b : ℝ) : EReal) = primalOptVal A G b c d M ∧
      subadditiveDualOptVal A G b c d I (OmegaLe A G M) = primalOptVal A G b c d M := by
  -- Step 1 (`main.tex:672-688`): Theorem 1 + conic representation equate `conicReprPrimalOptVal`
  -- with `primalOptVal`.
  have hprimal_eq : conicReprPrimalOptVal A G b c d Pi Phi Psi pi C =
      primalOptVal A G b c d M := by
    rw [conicReprPrimalOptVal_def, ← hrepr]
    exact inf_primalObj_convexHull_sliceLe_eq_primalOptVal A G b c d M
  rw [isStrongConicReprDual_iff] at hsd
  obtain ⟨α₀, γ₀, hdual_feas, hdual_opt⟩ := hsd
  rw [hprimal_eq] at hdual_opt
  rw [isConicReprDualFeasible_iff] at hdual_feas
  rcases hdual_feas with ⟨hγ, hc, hd, hPsi⟩
  obtain ⟨p₀, hp₀M, hp₀b⟩ := hfeas
  have hb_le : b ∈ OmegaLe A G M := ⟨p₀, hp₀M, hp₀b.le⟩
  -- Step 2 (`main.tex:707-721`): bound `sup_{p ∈ M^≤(b)} genInnerObj` by `-πᵀ γ₀`.
  have hsup_le :
      sSup ((fun p ↦ ((genInnerObj A G c d α₀ p : ℝ) : EReal)) '' sliceLe A G M b) ≤
        ((-dotProduct pi γ₀ : ℝ) : EReal) := by
    refine sSup_le ?_
    rintro _ ⟨p, hpS, rfl⟩
    have hz_hull : embedPoint p ∈ convexHull ℝ (embedPoint '' sliceLe A G M b) :=
      subset_convexHull ℝ _ ⟨p, hpS, rfl⟩
    rw [hrepr, mem_conicReprProj_iff] at hz_hull
    obtain ⟨w, hwC⟩ := hz_hull
    rw [conicGe_iff, ← toEucl_sub] at hwC
    have hinner : 0 ≤ inner ℝ (toEucl (Pi *ᵥ intVec p.1 + Phi *ᵥ p.2 + Psi *ᵥ w - pi))
        (toEucl γ₀) := ProperCone.mem_innerDual.mp hγ hwC
    rw [inner_toEucl_eq_dotProduct, sub_dotProduct, add_dotProduct, add_dotProduct,
      dotProduct_comm (Pi *ᵥ intVec p.1) γ₀, dotProduct_comm (Phi *ᵥ p.2) γ₀,
      dotProduct_comm (Psi *ᵥ w) γ₀,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hinner
    have hPi : Piᵀ *ᵥ γ₀ = -(Aᵀ *ᵥ α₀ - c) := by
      ext i; have := congrFun hc i; dsimp at *; linarith
    have hPhi : Phiᵀ *ᵥ γ₀ = -(Gᵀ *ᵥ α₀ - d) := by
      ext i; have := congrFun hd i; dsimp at *; linarith
    rw [hPi, hPhi, hPsi, zero_dotProduct, add_zero, neg_dotProduct, neg_dotProduct] at hinner
    rw [EReal.coe_le_coe_iff, genInnerObj_def]; linarith
  -- Step 3 (`main.tex:722-724`): deduce `F_{α₀}(b) = z*` and conclude by Proposition 5 & Prop. 4.
  have hgen_ge : primalOptVal A G b c d M ≤ generatorFun A G c d M α₀ b := by
    rw [← hdual_opt, generatorFun_def]
    simp only [genInnerObj_def] at hsup_le
    set s : EReal := sSup ((fun p ↦ ((dotProduct (Aᵀ *ᵥ α₀ - c) (intVec p.1) +
      dotProduct (Gᵀ *ᵥ α₀ - d) p.2 : ℝ) : EReal)) '' sliceLe A G M b)
    change s ≤ ((-dotProduct pi γ₀ : ℝ) : EReal) at hsup_le
    cases hs : s using EReal.rec with
    | bot => rw [EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
    | top => rw [hs] at hsup_le; simp at hsup_le
    | coe r =>
      rw [hs, EReal.coe_le_coe_iff] at hsup_le
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, dotProduct_comm b α₀]; linarith
  have hgen_eq : generatorFun A G c d M α₀ b = primalOptVal A G b c d M :=
    le_antisymm (generatorFun_le_primalOptVal A G b c d M α₀) hgen_ge
  have hreal_eq : ((generatorReal A G c d M α₀ b : ℝ) : EReal) = primalOptVal A G b c d M := by
    rw [(hwd α₀).coe_generatorReal hb_le, hgen_eq]
  have hdual_sadd : IsSubadditiveDualFeasible A G c d I (OmegaLe A G M)
      (generatorReal A G c d M α₀) := (hwd α₀).isSubadditiveDualFeasible hI
  refine ⟨α₀, hwd α₀, hdual_sadd, hreal_eq, le_antisymm
    (subadditiveDualOptVal_le_primalOptVal (OmegaEq_subset_OmegaLe A G M) hI) ?_⟩
  rw [← hreal_eq, subadditiveDualOptVal_def]
  exact le_sSup (Set.mem_image_of_mem _ hdual_sadd)

/-- Concrete intended-domain joint non-vacuity check for Theorem 2 (`strong_duality_via_generator`):
on the pure-integer packing MIP $\min \{ 2 x_0 : x_0 = 1, x_0 \in \mathbb{Z}_+ \}$ over
`M = conicMixedIntMonoid (nonnegOrthant (Fin 1))`, $\mathrm{conv}(\mathcal{M}^\le(1)) = [0, 1]$
is conic representable over `ProperCone.nonnegOrthant (Fin 2)` with strong conic dual, `F_α` is
well-defined for all `α`, and `strong_duality_via_generator` produces an optimal generator
subadditive dual solution with value `2`. -/
theorem strong_duality_via_generator_unit_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let G : Matrix (Fin 1) (Fin 0) ℝ := Matrix.of ![![ ]]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![2]
    let d : Fin 0 → ℝ := ![]
    let K := ProperCone.nonnegOrthant (Fin (1 + 0))
    let M := conicMixedIntMonoid K
    let Pi : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let Phi : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of ![![ ], ![ ]]
    let Psi : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of ![![ ], ![ ]]
    let pi : Fin 2 → ℝ := ![0, -1]
    let C := ProperCone.nonnegOrthant (Fin 2)
    (primalFeasible A G b M).Nonempty ∧
      (∀ α', IsWellDefinedGenerator A G c d M α') ∧
      convexHull ℝ (embedPoint '' sliceLe A G M b) = conicReprProj Pi Phi Psi pi C ∧
      IsStrongConicReprDual A G b c d Pi Phi Psi pi C ∧
      ∃ α₀ : Fin 1 → ℝ,
        IsSubadditiveDualFeasible A G c d (M : Set _) (OmegaLe A G M)
          (generatorReal A G c d M α₀) ∧
        ((generatorReal A G c d M α₀ b : ℝ) : EReal) = (2 : EReal) := by
  intro A G b c d K M Pi Phi Psi pi C
  let p₁ : (Fin 1 → ℤ) × (Fin 0 → ℝ) := (![1], ![])
  have hp₁M : p₁ ∈ M := by
    rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i
    change (0 : ℝ) ≤ Fin.append (intVec p₁.1) p₁.2 (Fin.castAdd 0 0)
    rw [Fin.append_left]; simp [p₁]
  have hp₁b : constraintMap A G p₁ = b := by
    ext i; fin_cases i; simp [constraintMap_def, A, G, b, p₁, dotProduct]
  have hfeas : (primalFeasible A G b M).Nonempty := ⟨p₁, hp₁M, hp₁b⟩
  have hM_nonneg : ∀ p ∈ M, 0 ≤ p.1 0 := by
    intro p hp
    rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff] at hp
    have h0 := hp (Fin.castAdd 0 0)
    change (0 : ℝ) ≤ Fin.append (intVec p.1) p.2 (Fin.castAdd 0 0) at h0
    rw [Fin.append_left, intVec_apply] at h0
    exact_mod_cast h0
  have hwd : ∀ α', IsWellDefinedGenerator A G c d M α' := by
    intro α' ω ⟨p₀, hp₀M, hp₀le⟩
    rw [generatorFun_def]
    set U := (fun p ↦ ((dotProduct (Aᵀ *ᵥ α' - c) (intVec p.1) +
      dotProduct (Gᵀ *ᵥ α' - d) p.2 : ℝ) : EReal)) '' sliceLe A G M ω
    have hbdd_lo : ((dotProduct (Aᵀ *ᵥ α' - c) (intVec p₀.1) +
        dotProduct (Gᵀ *ᵥ α' - d) p₀.2 : ℝ) : EReal) ≤ sSup U :=
      le_sSup (Set.mem_image_of_mem _ ⟨hp₀M, hp₀le⟩)
    have hω0 : 0 ≤ ω 0 := by
      have h1 := hp₀le 0
      have h2 := hM_nonneg p₀ hp₀M
      simp [constraintMap_def, A, G, dotProduct] at h1
      linarith [show (0 : ℝ) ≤ (p₀.1 0 : ℝ) by exact_mod_cast h2]
    set B : ℝ := |(α' 0 - 2)| * ω 0
    have hbdd_hi : sSup U ≤ (B : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨p, ⟨hpM, hple⟩, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hx0 : (0 : ℝ) ≤ (p.1 0 : ℝ) := by exact_mod_cast hM_nonneg p hpM
      have hxω : (p.1 0 : ℝ) ≤ ω 0 := by
        have h1 := hple 0; simp [constraintMap_def, A, G, dotProduct] at h1; linarith
      have hval : dotProduct (Aᵀ *ᵥ α' - c) (intVec p.1) + dotProduct (Gᵀ *ᵥ α' - d) p.2 =
          (α' 0 - 2) * (p.1 0 : ℝ) := by
        simp [A, G, c, d, mulVec, dotProduct]
      rw [hval]
      calc (α' 0 - 2) * (p.1 0 : ℝ) ≤ |α' 0 - 2| * (p.1 0 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hx0
        _ ≤ |α' 0 - 2| * ω 0 := mul_le_mul_of_nonneg_left hxω (abs_nonneg _)
    have hs_ntop : sSup U ≠ ⊤ := (hbdd_hi.trans_lt (EReal.coe_lt_top B)).ne
    have hs_nbot : sSup U ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hbdd_lo).ne'
    change ((dotProduct α' ω : ℝ) : EReal) - sSup U ≠ ⊥ ∧
      ((dotProduct α' ω : ℝ) : EReal) - sSup U ≠ ⊤
    rw [← EReal.coe_toReal hs_ntop hs_nbot, ← EReal.coe_sub]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hrepr : convexHull ℝ (embedPoint '' sliceLe A G M b) = conicReprProj Pi Phi Psi pi C := by
    let p₀ : (Fin 1 → ℤ) × (Fin 0 → ℝ) := 0
    have hp₀S : p₀ ∈ sliceLe A G M b := ⟨M.zero_mem, by intro i; fin_cases i; simp [b, p₀]⟩
    have hp₁S : p₁ ∈ sliceLe A G M b := ⟨hp₁M, hp₁b.le⟩
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨p, ⟨hpM, hple⟩, rfl⟩
        rw [mem_conicReprProj_iff]
        refine ⟨![], ?_⟩
        rw [conicGe_iff, ProperCone.mem_nonnegOrthant_iff]
        intro j; fin_cases j
        · have hx0 : (0 : ℝ) ≤ (p.1 0 : ℝ) := by exact_mod_cast hM_nonneg p hpM
          simpa [Pi, Phi, Psi, pi, dotProduct, embedPoint_def] using hx0
        · have hx1 : (p.1 0 : ℝ) ≤ 1 := by
            simpa [constraintMap_def, A, G, b, dotProduct] using hple 0
          suffices 0 ≤ -(p.1 0 : ℝ) + 1 by
            simpa [Pi, Phi, Psi, pi, dotProduct, embedPoint_def] using this
          linarith
      · intro z₁ ⟨w₁, hw₁⟩ z₂ ⟨w₂, hw₂⟩ u v hu hv huv
        refine ⟨![], ?_⟩
        rw [conicGe_iff, ProperCone.mem_nonnegOrthant_iff] at hw₁ hw₂ ⊢
        intro j; fin_cases j
        · have h1 : 0 ≤ z₁.1 0 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hw₁ 0
          have h2 : 0 ≤ z₂.1 0 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hw₂ 0
          suffices 0 ≤ u * z₁.1 0 + v * z₂.1 0 by
            simpa [Pi, Phi, Psi, pi, dotProduct] using this
          nlinarith
        · have h1 : 0 ≤ -z₁.1 0 + 1 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hw₁ 1
          have h2 : 0 ≤ -z₂.1 0 + 1 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hw₂ 1
          suffices 0 ≤ -(v * z₂.1 0) + -(u * z₁.1 0) + 1 by
            simpa [Pi, Phi, Psi, pi, dotProduct] using this
          nlinarith
    · intro z hz
      rw [mem_conicReprProj_iff] at hz
      obtain ⟨w, hwC⟩ := hz
      rw [conicGe_iff, ProperCone.mem_nonnegOrthant_iff] at hwC
      have ht0 : 0 ≤ z.1 0 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hwC 0
      have ht1 : z.1 0 ≤ 1 := by
        have h : 0 ≤ -z.1 0 + 1 := by simpa [Pi, Phi, Psi, pi, dotProduct] using hwC 1
        linarith
      set t : ℝ := z.1 0
      have hz_eq : z = (1 - t) • embedPoint p₀ + t • embedPoint p₁ := by
        ext i
        · fin_cases i; simp [p₀, p₁, t, embedPoint_def]
        · exact Fin.elim0 i
      rw [hz_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hp₀S))
        (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hp₁S))
        (by linarith) ht0 (by ring)
  have hprimal_val : primalOptVal A G b c d M = (2 : EReal) := by
    rw [primalOptVal_def]
    refine le_antisymm ?_ ?_
    · have hp₁feas : p₁ ∈ primalFeasible A G b M := ⟨hp₁M, hp₁b⟩
      refine (sInf_le (Set.mem_image_of_mem _ hp₁feas)).trans_eq ?_
      have hobj : primalObj c d p₁ = 2 := by simp [primalObj_def, c, d, p₁, dotProduct]
      rw [hobj]; norm_cast
    · refine le_sInf ?_
      rintro _ ⟨p, ⟨_, hpb⟩, rfl⟩
      have hx1 : (p.1 0 : ℝ) = 1 := by
        have h := congrFun hpb 0
        have hc0 : constraintMap A G p 0 = (p.1 0 : ℝ) := by
          simp [constraintMap_def, A, G, dotProduct]
        rw [hc0] at h; exact h
      have hobj : primalObj c d p = 2 := by simp [primalObj_def, c, d, dotProduct, hx1]
      dsimp only; rw [hobj]; norm_cast
  have hsd : IsStrongConicReprDual A G b c d Pi Phi Psi pi C := by
    rw [isStrongConicReprDual_iff]
    have hfeas_d : IsConicReprDualFeasible A G c d Pi Phi Psi C ![2] ![0, 0] := by
      rw [isConicReprDualFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
          ProperCone.mem_nonnegOrthant_iff]
        intro j; fin_cases j <;> simp
      · ext i; fin_cases i; simp [A, Pi, c]
      · ext j; exact Fin.elim0 j
      · ext j; exact Fin.elim0 j
    refine ⟨![2], ![0, 0], hfeas_d, ?_⟩
    rw [conicReprPrimalOptVal_def, ← hrepr, inf_primalObj_convexHull_sliceLe_eq_primalOptVal,
      hprimal_val]
    have hdp : dotProduct b ![2] + dotProduct pi ![0, 0] = 2 := by simp [b, pi, dotProduct]
    rw [hdp]; norm_cast
  obtain ⟨α₀, _, hdual0, hval0, _⟩ :=
    strong_duality_via_generator A G b c d M Pi Phi Psi pi C hfeas hwd hrepr hsd
      (isIntegralGeneratingSet_self M)
  rw [hprimal_val] at hval0
  exact ⟨hfeas, hwd, hrepr, hsd, α₀, hdual0, hval0⟩

end StrongGeneratorDuality

end Papers.arxiv_2410_21467
