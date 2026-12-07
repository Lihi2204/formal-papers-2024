module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12282.TorusCharacters
public import TauCeti.Geometry.Lie.Subgroup.Torus

import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Maximal-Torus Weight Multiplicities and Rank Invariance

Maximal-torus weight multiplicities, finite weight sets, and weight-bounded predicates for
unitary irreducible representations of compact topological groups, together with character
identification (`irrepClass_eq_of_character_eq`), torus rank invariance, and weight-bound transport
across coordinate isomorphisms `e : T ≃ₜ* CompactTorus r`.

## Main declarations

* `Papers.«arxiv-2410.12282».torusWeightMult`: Fourier weight multiplicity of `m : Fin r → ℤ` in
  the restriction of `i : IrrepClass ℂ G` along `e : T ≃ₜ* CompactTorus r`.
* `Papers.«arxiv-2410.12282».torusWeights`: set of weights `m : Fin r → ℤ` occurring with nonzero
  multiplicity in `i : IrrepClass ℂ G`.
* `Papers.«arxiv-2410.12282».character_eq_sum_torusWeights`: Fourier expansion of the torus
  character over `torusWeights e i`.
* `Papers.arxiv_2410_12282.hasBoundedTorusWeights`,
  `Papers.arxiv_2410_12282.hasBoundedTorusWeightSum`: `ℓ^∞` and `ℓ¹` torus weight-bound
  predicates on `IrrepClass ℂ G`.
* `Papers.arxiv_2410_12282.hasBoundedTorusWeights_transport`: linear-coordinate bound transport
  between two torus parameterizations `e : T ≃ₜ* CompactTorus r` and
  `e₀ : T ≃ₜ* CompactTorus r₀`.
* `Papers.arxiv_2410_12282.eq_finrank_of_continuousMulEquiv_compactTorus`: equality of compact
  torus rank `r` and Lie-algebra dimension `dim Lie(T)`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282v1`):
  * Section 3 (`lines 279–282`): `torusWeightMult`, `torusWeights`, `hasBoundedTorusWeights`,
    `hasBoundedTorusWeightSum`, `character_eq_sum_torusWeights`,
    `eq_finrank_of_continuousMulEquiv_compactTorus`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter MeasureTheory TauCeti
open scoped ContDiff InnerProductSpace Manifold

private noncomputable def congrRepEquiv {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (ρ : ContRepresentation 𝕜 G V) :
    ρ.toRepresentation.Equiv (ContinuousLinearEquiv.congr e ρ).toRepresentation :=
  let φ := ρ.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

private lemma exists_torusWeightTuple_of_finrank {r : ℕ} (n : ℕ) :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (ρ : ContRepresentation ℂ (CompactTorus r) V) (hρ : Continuous ρ)
      (_ : ρ.IsUnitary) (_ : Module.finrank ℂ V = n),
      ∃ w : Fin n → (Fin r → ℤ), ∀ t : CompactTorus r,
        ContRepresentation.character ρ hρ t =
          ∑ a : Fin n, ∏ j : Fin r,
            fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j)) := by
  induction n with
  | zero =>
    intro V _ _ _ ρ hρ _ hn
    have _ : Subsingleton V := (Module.finrank_zero_iff (R := ℂ) (M := V)).mp hn
    refine ⟨Fin.elim0, fun t ↦ ?_⟩
    rw [ContRepresentation.character_apply, Fin.sum_univ_zero,
      show (ρ t : V →ₗ[ℂ] V) = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
  | succ n ih =>
    intro V _ _ _ ρ hρ hunit hn; classical
    have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
    have hex : ∃ k : ℕ, ∃ W : Subrepresentation ρ.toRepresentation,
        W ≠ ⊥ ∧ Module.finrank ℂ W.toSubmodule = k :=
      ⟨Module.finrank ℂ (⊤ : Subrepresentation ρ.toRepresentation).toSubmodule,
        ⊤, top_ne_bot, rfl⟩
    obtain ⟨W, hW_ne, hW_dim⟩ := Nat.find_spec hex
    have hW_sub : W.toSubmodule ≠ ⊥ := fun h ↦ hW_ne
      (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
    have _ : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hW_sub
    have hW_irr : Representation.IsIrreducible W.toRepresentation := by
      refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU_ne ↦ ?_⟩
      let U' : Subrepresentation ρ.toRepresentation :=
        ⟨U.toSubmodule.map W.toSubmodule.subtype,
          fun t _ ⟨u, hu, hux⟩ ↦ hux ▸ ⟨W.toRepresentation t u, U.apply_mem_toSubmodule t hu, rfl⟩⟩
      have hU_sub : U.toSubmodule ≠ ⊥ := fun h ↦ hU_ne
        (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
      have _ : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hU_sub
      have hmap_dim : Module.finrank ℂ U'.toSubmodule = Module.finrank ℂ U.toSubmodule :=
        W.toSubmodule.finrank_map_subtype_eq U.toSubmodule
      have hU'_ne : U' ≠ ⊥ := fun h ↦ by
        have h0 : Module.finrank ℂ U.toSubmodule = 0 := by
          rw [← hmap_dim, congrArg Subrepresentation.toSubmodule h,
            Subrepresentation.toSubmodule_bot, finrank_bot]
        exact not_subsingleton U.toSubmodule ((Module.finrank_zero_iff (R := ℂ)).mp h0)
      have hmin : Nat.find hex ≤ Module.finrank ℂ U.toSubmodule :=
        hmap_dim ▸ Nat.find_min' hex ⟨U', hU'_ne, rfl⟩
      exact Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (hW_dim ▸ hmin)))
    have hW_one : Module.finrank ℂ W.toSubmodule = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative W.toRepresentation
    let ρ₁ := ρ.subrepresentation W.toSubmodule fun g _ hv ↦ W.apply_mem_toSubmodule g hv
    have hρ₁ : Continuous ρ₁ := ContRepresentation.continuous_subrepresentation hρ
    have hirr₁ : ρ₁.toRepresentation.IsIrreducible := by
      rwa [W.toRepresentation_subrepresentation_toSubmodule]
    let e₁ : W.toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1) :=
      ((stdOrthonormalBasis ℂ W.toSubmodule).reindex (finCongr hW_one)).repr
    obtain ⟨j_cl, u, hu⟩ := (isIrrepSkeleton_model ℂ (CompactTorus r)).exists_congr_eq 1
      (ContinuousLinearEquiv.congr e₁.toContinuousLinearEquiv ρ₁)
      (ContinuousLinearEquiv.continuous_congr _ hρ₁)
      ((hunit.subrepresentation _).congr e₁) (ContinuousLinearEquiv.isIrreducible_congr _ hirr₁)
    obtain ⟨m₀, rfl⟩ := torusIrrepClass_surjective r j_cl
    have hchar₁ : ∀ t : CompactTorus r, W.toRepresentation.character t =
        ∏ j : Fin r, fourier (T := (1 : ℝ)) (m₀ j) (Multiplicative.toAdd (t j)) := fun t ↦ by
      have hc₁ := congrRepEquiv e₁.toContinuousLinearEquiv ρ₁
      have hc₂ := congrRepEquiv u.toContinuousLinearEquiv
        (ContinuousLinearEquiv.congr e₁.toContinuousLinearEquiv ρ₁)
      rw [hu] at hc₂
      rw [← W.toRepresentation_subrepresentation_toSubmodule,
        congrFun (Representation.char_iso (hc₁.trans hc₂)) t,
        ← ContRepresentation.coe_character
          (hπ := (IrrepClass.model (torusIrrepClass r m₀)).continuous_rep),
        character_torusIrrepClass_apply]
    let W' := hunit.orthogonalSubrepresentation W
    have hcompl : IsCompl W W' := hunit.isCompl_orthogonalSubrepresentation W
    have hdim_sum := Submodule.finrank_add_eq_of_isCompl
      (Subrepresentation.isCompl_toSubmodule.mpr hcompl)
    let ρ₂ := ρ.subrepresentation W'.toSubmodule fun g _ hv ↦ W'.apply_mem_toSubmodule g hv
    obtain ⟨w', hw'⟩ := ih ρ₂ (ContRepresentation.continuous_subrepresentation hρ)
      (hunit.subrepresentation _) (by omega)
    refine ⟨Fin.cons m₀ w', fun t ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    rw [← hw' t, ContRepresentation.coe_character,
      congrFun (Representation.char_iso (Subrepresentation.equivProdOfIsCompl hcompl)) t]
    change LinearMap.trace ℂ _
      (LinearMap.prodMap (W.toRepresentation t) (W'.toRepresentation t)) = _
    rw [LinearMap.trace_prodMap']
    change W.toRepresentation.character t + W'.toRepresentation.character t = _
    rw [hchar₁ t, ContRepresentation.coe_character,
      W'.toRepresentation_subrepresentation_toSubmodule]

section TorusWeights

variable {G : Type*} [Group G] [TopologicalSpace G] {T : Subgroup G} {r : ℕ}

/-- Multiplicity of the torus weight `m : Fin r → ℤ` in the restriction of `i : IrrepClass ℂ G`
along `e : T ≃ₜ* CompactTorus r`, defined by the Fourier inner product on `CompactTorus r`. -/
noncomputable def torusWeightMult (e : T ≃ₜ* CompactTorus r)
    (i : IrrepClass ℂ G) (m : Fin r → ℤ) : ℂ :=
  ∫ t : CompactTorus r,
    (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e.symm t : G) ∂haarProb (CompactTorus r)

/-- Definitional unfolding of `torusWeightMult`. -/
theorem torusWeightMult_def (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) (m : Fin r → ℤ) :
    torusWeightMult e i m = ∫ t : CompactTorus r,
      (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
        ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep (e.symm t : G) ∂haarProb (CompactTorus r) := by rfl

/-- Every irreducible unitary representation `i : IrrepClass ℂ G` restricts along
`e : T ≃ₜ* CompactTorus r` to a finite sum of `dim i` 1-dimensional torus Fourier characters. -/
theorem exists_torusWeightTuple (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    ∃ w : Fin (IrrepClass.model i).dim → (Fin r → ℤ), ∀ t : CompactTorus r,
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e.symm t : G) =
        ∑ a : Fin (IrrepClass.model i).dim,
          ∏ j : Fin r, fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j)) := by
  let M := IrrepClass.model i
  let φ : CompactTorus r →* G := T.subtype.comp e.symm.toMulEquiv.toMonoidHom
  have hφ : Continuous φ := continuous_subtype_val.comp e.symm.continuous
  obtain ⟨w, hw⟩ := exists_torusWeightTuple_of_finrank M.dim (M.rep.restrict φ)
    (M.continuous_rep.comp hφ) (M.isUnitary.restrict φ) finrank_euclideanSpace_fin
  exact ⟨w, fun t ↦ (congrArg (· t)
    (ContRepresentation.character_restrict M.rep M.continuous_rep φ hφ)).symm.trans (hw t)⟩

/-- Given any torus weight decomposition `w` of `i : IrrepClass ℂ G` along `e`, the Fourier
coefficient `torusWeightMult e i m` equals the number of indices `a` with `w a = m`. -/
theorem torusWeightMult_eq_natCast_card (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G)
    {w : Fin (IrrepClass.model i).dim → (Fin r → ℤ)}
    (hw : ∀ t : CompactTorus r,
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e.symm t : G) =
        ∑ a : Fin (IrrepClass.model i).dim,
          ∏ j : Fin r, fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j)))
    (m : Fin r → ℤ) :
    torusWeightMult e i m =
      ((Finset.univ.filter (fun a : Fin (IrrepClass.model i).dim ↦ w a = m)).card : ℂ) := by
  classical
  let b := stdCharacterBasis ℂ (CompactTorus r)
  have hortho : ∀ m' : Fin r → ℤ,
      (∫ t : CompactTorus r,
        (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
          (∏ j : Fin r, fourier (T := (1 : ℝ)) (m' j) (Multiplicative.toAdd (t j)))
        ∂haarProb (CompactTorus r)) = if m' = m then 1 else 0 := fun m' ↦ by
    have hb := orthonormal_iff_ite.mp b.orthonormal (torusIrrepClass r m) (torusIrrepClass r m')
    rw [Submodule.coe_inner, coe_stdCharacterBasis, coe_characterFamily, coe_characterFamily,
      ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
      ContinuousMap.inner_toLp,
      show (torusIrrepClass r m = torusIrrepClass r m') ↔ m' = m from
        ⟨fun h ↦ (torusIrrepClass_injective r h).symm, fun h ↦ h ▸ rfl⟩] at hb
    refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans
      (by rw [hb]; split_ifs <;> rfl)
    rw [← character_torusIrrepClass_apply r m t, ← character_torusIrrepClass_apply r m' t,
      mul_comm]
  have hc_prod : ∀ k : Fin r → ℤ, Continuous fun t : CompactTorus r ↦
      ∏ j : Fin r, fourier (T := (1 : ℝ)) (k j) (Multiplicative.toAdd (t j)) := fun k ↦
    continuous_finsetProd _ fun j _ ↦
      (fourier (T := (1 : ℝ)) (k j)).continuous.comp (continuous_toAdd.comp (continuous_apply j))
  have hint : ∀ a : Fin (IrrepClass.model i).dim,
      Integrable (fun t : CompactTorus r ↦
        (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
          (∏ j : Fin r, fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j))))
        (haarProb (CompactTorus r)) := fun a ↦ by
    have hm := hc_prod m; have hw_a := hc_prod (w a)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  rw [torusWeightMult_def, show (fun t : CompactTorus r ↦
      (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
        ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep (e.symm t : G)) =
      fun t ↦ ∑ a : Fin (IrrepClass.model i).dim,
        (starRingEnd ℂ (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))) *
          (∏ j : Fin r, fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j))) from
      funext fun t ↦ by rw [hw t, Finset.mul_sum],
    integral_finsetSum _ fun a _ ↦ hint a]
  simp_rw [hortho]; simp [Finset.sum_boole]

/-- Every torus weight multiplicity `torusWeightMult e i m` is a natural number cast to `ℂ`. -/
theorem exists_nat_torusWeightMult_eq (e : T ≃ₜ* CompactTorus r)
    (i : IrrepClass ℂ G) (m : Fin r → ℤ) :
    ∃ k : ℕ, torusWeightMult e i m = (k : ℂ) := by
  obtain ⟨w, hw⟩ := exists_torusWeightTuple e i
  exact ⟨_, torusWeightMult_eq_natCast_card e i hw m⟩

/-- The set of torus weights `m : Fin r → ℤ` occurring with nonzero multiplicity in the
restriction of `i : IrrepClass ℂ G` along `e : T ≃ₜ* CompactTorus r`. -/
def torusWeights (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) : Set (Fin r → ℤ) :=
  {m : Fin r → ℤ | torusWeightMult e i m ≠ 0}

/-- Definitional unfolding of `torusWeights`. -/
theorem torusWeights_def (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    torusWeights e i = {m : Fin r → ℤ | torusWeightMult e i m ≠ 0} := by rfl

@[simp, grind =]
theorem mem_torusWeights_iff {e : T ≃ₜ* CompactTorus r} {i : IrrepClass ℂ G} {m : Fin r → ℤ} :
    m ∈ torusWeights e i ↔ torusWeightMult e i m ≠ 0 := by rw [torusWeights_def]; rfl

/-- Given a torus weight decomposition `w` for `i : IrrepClass ℂ G`, `torusWeights e i` equals
`Set.range w`. -/
theorem torusWeights_eq_range (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G)
    {w : Fin (IrrepClass.model i).dim → (Fin r → ℤ)}
    (hw : ∀ t : CompactTorus r,
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e.symm t : G) =
        ∑ a : Fin (IrrepClass.model i).dim,
          ∏ j : Fin r, fourier (T := (1 : ℝ)) (w a j) (Multiplicative.toAdd (t j))) :
    torusWeights e i = Set.range w := by
  ext m; rw [mem_torusWeights_iff, torusWeightMult_eq_natCast_card e i hw m, Nat.cast_ne_zero,
    Finset.card_ne_zero]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]

/-- Every irreducible unitary representation has finitely many torus weights. -/
theorem finite_torusWeights (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    (torusWeights e i).Finite := by
  obtain ⟨w, hw⟩ := exists_torusWeightTuple e i
  exact torusWeights_eq_range e i hw ▸ Set.finite_range w

/-- Every irreducible unitary representation has at least one torus weight. -/
theorem nonempty_torusWeights (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G) :
    (torusWeights e i).Nonempty := by
  obtain ⟨w, hw⟩ := exists_torusWeightTuple e i
  have _ : Nonempty (Fin (IrrepClass.model i).dim) :=
    Fin.pos_iff_nonempty.mp (IrrepClass.model i).dim_pos
  exact torusWeights_eq_range e i hw ▸ Set.range_nonempty w

/-- On the torus `T`, the character of `i : IrrepClass ℂ G` expands as the finite sum over
`torusWeights e i` weighted by `torusWeightMult e i m`. -/
theorem character_eq_sum_torusWeights (e : T ≃ₜ* CompactTorus r) (i : IrrepClass ℂ G)
    (t : CompactTorus r) :
    ContRepresentation.character (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (e.symm t : G) =
      ∑ m ∈ (finite_torusWeights e i).toFinset,
        torusWeightMult e i m *
          ∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
  classical
  obtain ⟨w, hw⟩ := exists_torusWeightTuple e i
  have hfin_eq : (finite_torusWeights e i).toFinset = Finset.univ.image w := by
    ext m; simp [torusWeights_eq_range e i hw]
  rw [hw t, hfin_eq, ← Finset.sum_fiberwise_of_maps_to
    (fun a _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [torusWeightMult_eq_natCast_card e i hw m,
    Finset.sum_congr rfl (g := fun _ ↦
      ∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)))
      (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- Predicate stating that every torus weight `m ∈ torusWeights e i` satisfies `|m j| ≤ n` for all
coordinates `j : Fin r`. -/
def hasBoundedTorusWeights (e : T ≃ₜ* CompactTorus r) (n : ℕ) (i : IrrepClass ℂ G) : Prop :=
  ∀ m ∈ torusWeights e i, ∀ j : Fin r, |m j| ≤ (n : ℤ)

/-- Definitional unfolding of `hasBoundedTorusWeights`. -/
theorem hasBoundedTorusWeights_def (e : T ≃ₜ* CompactTorus r) (n : ℕ) (i : IrrepClass ℂ G) :
    hasBoundedTorusWeights e n i =
      (∀ m ∈ torusWeights e i, ∀ j : Fin r, |m j| ≤ (n : ℤ)) := by rfl

/-- Predicate stating that every torus weight `m ∈ torusWeights e i` has `ℓ¹` weight sum
`∑ j, |m j| ≤ n`. -/
def hasBoundedTorusWeightSum (e : T ≃ₜ* CompactTorus r) (n : ℕ) (i : IrrepClass ℂ G) : Prop :=
  ∀ m ∈ torusWeights e i, (∑ j : Fin r, |m j|) ≤ (n : ℤ)

/-- Definitional unfolding of `hasBoundedTorusWeightSum`. -/
theorem hasBoundedTorusWeightSum_def (e : T ≃ₜ* CompactTorus r) (n : ℕ) (i : IrrepClass ℂ G) :
    hasBoundedTorusWeightSum e n i =
      (∀ m ∈ torusWeights e i, (∑ j : Fin r, |m j|) ≤ (n : ℤ)) := by rfl

/-- Bounding the `ℓ¹` torus weight sum by `n` implies bounding every coordinate by `n`. -/
theorem hasBoundedTorusWeightSum.hasBoundedTorusWeights {e : T ≃ₜ* CompactTorus r} {n : ℕ}
    {i : IrrepClass ℂ G} (h : hasBoundedTorusWeightSum e n i) :
    hasBoundedTorusWeights e n i := fun m hm j ↦
  (Finset.single_le_sum (f := fun l ↦ |m l|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans (h m hm)

/-- Bounding every torus weight coordinate by `n` bounds the `ℓ¹` torus weight sum by `r * n`. -/
theorem hasBoundedTorusWeights.hasBoundedTorusWeightSum_mul {e : T ≃ₜ* CompactTorus r} {n : ℕ}
    {i : IrrepClass ℂ G} (h : hasBoundedTorusWeights e n i) :
    hasBoundedTorusWeightSum e (r * n) i := fun m hm ↦ by
  calc (∑ j : Fin r, |m j|)
      ≤ ∑ _j : Fin r, (n : ℤ) := Finset.sum_le_sum fun j _ ↦ h m hm j
    _ = ((r * n : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

end TorusWeights

section WeightTransportAndRank

/-- Two unitary irreducible classes in `IrrepClass ℂ G` coincide whenever their characters agree
pointwise on `G`. -/
theorem irrepClass_eq_of_character_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {i j : IrrepClass ℂ G}
    (hchar : ∀ g : G, ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep g =
      ContRepresentation.character (IrrepClass.model j).rep
        (IrrepClass.model j).continuous_rep g) : i = j := by
  classical
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let b := stdCharacterBasis ℂ G
  have hbi : b i = b j := Subtype.ext <| by
    rw [coe_stdCharacterBasis, coe_characterFamily, coe_characterFamily,
      ContRepresentation.characterLp_def, ContRepresentation.characterLp_def]
    exact congrArg (ContinuousMap.toLp 2 (haarProb G) ℂ) (ContinuousMap.ext hchar)
  by_contra hne
  have h1 : ⟪b i, b i⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp b.orthonormal i i
  have h0 : ⟪b i, b j⟫_ℂ = 0 := by simpa [hne] using orthonormal_iff_ite.mp b.orthonormal i j
  rw [hbi] at h1 h0; exact one_ne_zero (h1.symm.trans h0)

/-- Injectivity of torus Fourier characters on `CompactTorus k`. -/
theorem fourier_prod_inj {k : ℕ} (u v : Fin k → ℤ)
    (huv : ∀ t : CompactTorus k,
      (∏ l : Fin k, fourier (T := (1 : ℝ)) (u l) (Multiplicative.toAdd (t l))) =
        ∏ l : Fin k, fourier (T := (1 : ℝ)) (v l) (Multiplicative.toAdd (t l))) : u = v :=
  torusIrrepClass_injective k <| irrepClass_eq_of_character_eq fun t ↦ by
    rw [character_torusIrrepClass_apply, character_torusIrrepClass_apply, huv t]

private noncomputable def compactTorusDualHom {r r₀ : ℕ}
    (φ : CompactTorus r₀ ≃ₜ* CompactTorus r) :
    {ψ : (Fin r → ℤ) →+ (Fin r₀ → ℤ) // ∀ (m : Fin r → ℤ) (t : CompactTorus r₀),
      (∏ l : Fin r₀, fourier (T := (1 : ℝ)) (ψ m l) (Multiplicative.toAdd (t l))) =
        ∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (φ t j))} := by
  have hex : ∀ m : Fin r → ℤ, ∃ m' : Fin r₀ → ℤ, ∀ t : CompactTorus r₀,
      (∏ l : Fin r₀, fourier (T := (1 : ℝ)) (m' l) (Multiplicative.toAdd (t l))) =
        ∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (φ t j)) := fun m ↦ by
    let ρ : ContRepresentation ℂ (CompactTorus r₀) ℂ :=
      (torusFourierRep r m).restrict φ.toMulEquiv.toMonoidHom
    obtain ⟨w, hw⟩ := exists_torusWeightTuple_of_finrank 1 ρ
      ((continuous_torusFourierRep r m).comp φ.continuous)
      ((isUnitary_torusFourierRep r m).restrict _) (Module.finrank_self ℂ)
    refine ⟨w 0, fun t ↦ ?_⟩
    have htr : ContRepresentation.character ρ
        ((continuous_torusFourierRep r m).comp φ.continuous) t =
        ∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (φ t j)) := by
      rw [ContRepresentation.character_apply, show (ρ t : ℂ →ₗ[ℂ] ℂ) =
          (∏ j : Fin r, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (φ t j))) •
            LinearMap.id from LinearMap.ext fun _ ↦ by simp [ρ],
        map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
    simpa only [Fin.sum_univ_one] using (hw t).symm.trans htr
  choose ψ hψ using hex
  have hadd : ∀ {k : ℕ} (a b : Fin k → ℤ) (s : CompactTorus k),
      (∏ j : Fin k, fourier (T := (1 : ℝ)) ((a + b) j) (Multiplicative.toAdd (s j))) =
        (∏ j : Fin k, fourier (T := (1 : ℝ)) (a j) (Multiplicative.toAdd (s j))) *
          ∏ j : Fin k, fourier (T := (1 : ℝ)) (b j) (Multiplicative.toAdd (s j)) := fun a b s ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [Pi.add_apply, fourier_apply, add_zsmul, AddCircle.toCircle_add, Circle.coe_mul]
  exact ⟨⟨⟨ψ, fourier_prod_inj _ _ fun t ↦ by rw [hψ 0 t]; simp⟩,
    fun a b ↦ fourier_prod_inj _ _ fun t ↦ by
      rw [hψ (a + b) t, hadd, ← hψ a t, ← hψ b t, ← hadd]⟩, hψ⟩

/-- Topological isomorphism of compact tori preserves rank. -/
theorem compactTorus_rank_eq {r r₀ : ℕ} (φ : CompactTorus r₀ ≃ₜ* CompactTorus r) :
    r = r₀ := by
  let d₁ := compactTorusDualHom φ
  let d₂ := compactTorusDualHom φ.symm
  let eqv : (Fin r → ℤ) ≃+ (Fin r₀ → ℤ) :=
    { toFun := d₁.1, invFun := d₂.1
      left_inv := fun m ↦ fourier_prod_inj _ _ fun s ↦ by
        rw [d₂.2 _ s, d₁.2 m (φ.symm s), φ.apply_symm_apply]
      right_inv := fun m ↦ fourier_prod_inj _ _ fun s ↦ by
        rw [d₁.2 _ s, d₂.2 m (φ s), φ.symm_apply_apply]
      map_add' := d₁.1.map_add }
  simpa using eqv.toIntLinearEquiv.finrank_eq

/-- Boundedness of torus weights transports linearly under change of torus parameterization. -/
theorem hasBoundedTorusWeights_transport {G : Type*} [Group G] [TopologicalSpace G]
    {T : Subgroup G} {r r₀ : ℕ} (e : T ≃ₜ* CompactTorus r) (e₀ : T ≃ₜ* CompactTorus r₀) :
    ∃ K : ℕ, ∀ (n : ℕ) (i : IrrepClass ℂ G),
      hasBoundedTorusWeights e n i → hasBoundedTorusWeights e₀ (K * n) i := by
  let φ : CompactTorus r₀ ≃ₜ* CompactTorus r := e₀.symm.trans e
  obtain ⟨ψHom, hψ⟩ := compactTorusDualHom φ
  let K : ℕ := ∑ j : Fin r, ∑ l : Fin r₀, (ψHom (Pi.single j 1) l).natAbs
  refine ⟨K, fun n i hbound m' hm' l ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_torusWeightTuple e i
  have hw₀ : ∀ t : CompactTorus r₀,
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e₀.symm t : G) =
        ∑ a : Fin (IrrepClass.model i).dim,
          ∏ l : Fin r₀, fourier (T := (1 : ℝ)) (ψHom (w a) l) (Multiplicative.toAdd (t l)) :=
    fun t ↦ by
      rw [show (e₀.symm t : G) = (e.symm (φ t) : G) by simp [φ], hw (φ t)]
      exact Finset.sum_congr rfl fun a _ ↦ (hψ (w a) t).symm
  obtain ⟨a, rfl⟩ := (torusWeights_eq_range e₀ i hw₀ ▸ hm' : m' ∈ Set.range (ψHom ∘ w))
  have hwa : w a ∈ torusWeights e i := torusWeights_eq_range e i hw ▸ Set.mem_range_self a
  have hψ_sum : ψHom (w a) l = ∑ j : Fin r, w a j * ψHom (Pi.single j 1) l := by
    conv_lhs => rw [show w a = ∑ j : Fin r, w a j • Pi.single j (1 : ℤ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [_root_.map_zsmul]; simp
  dsimp only; rw [hψ_sum]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      |w a j * ψHom (Pi.single j 1) l| ≤
        (n : ℤ) * ((∑ l' : Fin r₀, (ψHom (Pi.single j 1) l').natAbs : ℕ) : ℤ) := fun j _ ↦ by
    rw [abs_mul]
    have h2 : |ψHom (Pi.single j 1) l| ≤
        ((∑ l' : Fin r₀, (ψHom (Pi.single j 1) l').natAbs : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Nat.cast_le.mpr (Finset.single_le_sum
        (f := fun l' : Fin r₀ ↦ (ψHom (Pi.single j 1) l').natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))
    exact mul_le_mul (hbound (w a) hwa j) h2 (abs_nonneg _) (Nat.cast_nonneg n)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]; push_cast [K]; ring_nf; exact le_rfl

/-- Every torus isomorphism `e : T ≃ₜ* CompactTorus r` of a torus `T ≤ G` has `r` equal to the
Lie-algebraic rank `dim Lie(T)`. -/
theorem eq_finrank_of_continuousMulEquiv_compactTorus {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsTorus T) (e : T ≃ₜ* CompactTorus r) :
    let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
    r = Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T) := by
  let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞; dsimp only
  obtain ⟨e₀⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  exact compactTorus_rank_eq ((e₀.trans (piCircleEquivCompactTorus _)).symm.trans e)

end WeightTransportAndRank

end Papers.arxiv_2410_12282
