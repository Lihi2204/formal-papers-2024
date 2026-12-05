module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler J. Evans, Alice Fialowski, Yong Yang,
   "On the cohomology of restricted Heisenberg Lie algebras", arXiv:2402.14249,
   https://arxiv.org/abs/2402.14249, DOI: https://doi.org/10.1016/j.laa.2024.06.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Lie.RestrictedCohomology
public import Papers.arxiv_2402_14249.Defs

/-!
# Swap Lemma, Six-Term Exact Sequence, and Frobenius Dual Basis (`arXiv:2402.14249`)

Formalization of Section 2.3 of Evans--Fialowski--Yang (`arXiv:2402.14249`): independence of
`ind^2` from the choice of `φ`-compatible map, the swap lemma for exact underlying `2`-cochains,
the Hochschild six-term exact sequence for trivial coefficients, the explicit formula equating the
connecting homomorphism `Δ` with `ind^2`, and the explicit Frobenius dual basis of
`Hom_Fr(h_m^λ, F)`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_14249.ind₂_of_twoCochain_eq`,
  `Papers.arxiv_2402_14249.ind₂_eq_of_isPhiCompatible`: independence of `ind^2` from the
  choice of `φ`-compatible companion map.
* `Papers.arxiv_2402_14249.lemma_swap`,
  `Papers.arxiv_2402_14249.lemma_swap_decomp`: swap lemma for restricted `2`-cochains whose
  ordinary component is a `2`-coboundary `d^1(ψ)`.
* `Papers.arxiv_2402_14249.hochschild_six_term_exact`,
  `Papers.arxiv_2402_14249.hochschild_decoupled_exact`,
  `Papers.arxiv_2402_14249.hochschild_short_exact_of_delta_zero`: exactness of the Hochschild
  six-term sequence and its decoupled and short exact specializations for trivial coefficients.
* `Papers.arxiv_2402_14249.connectingDelta_eq_ind₂`,
  `Papers.arxiv_2402_14249.connectingDelta_eq_d₂Star_map`: explicit formula relating the
  connecting homomorphism `Δ` to `ind^2`.
* `Papers.arxiv_2402_14249.restrictedBasis`,
  `Papers.arxiv_2402_14249.frobeniusDualBasis_heisenberg`,
  `Papers.arxiv_2402_14249.finrank_frobeniusHom_heisenberg`: canonical basis of
  `RestrictedHeisenberg p F m lam`, Frobenius dual basis `{ē^i}`, and dimension `2m + 1`.
-/

public section

namespace Papers.arxiv_2402_14249

open LieAlgebra.RestrictedCohomology

/-! ### Independence of `ind^2` and the Swap Lemma -/

section SwapLemma

variable {p : ℕ} {F : Type*} [Fact p.Prime] [CommRing F] [CharP F p]
  {L : Type*} [LieRing L] [LieAlgebra F L] [LieAlgebra.Restricted p F L]

/-- With trivial coefficients, the companion map `(d^2_* x).map = ind^2(x.cochain)` depends only
on the underlying scalar `2`-cochain `x.cochain`, not on the choice of compatible map `x.map`. -/
theorem ind₂_of_twoCochain_eq {x y : TwoCochain p F L} (h : x.cochain = y.cochain) :
    (d₂Star p F L x).map = (d₂Star p F L y).map :=
  LieAlgebra.RestrictedCohomology.ind₂_of_twoCochain_eq p F L h

/-- If `ω₁` and `ω₂` are both `φ`-compatible, then `(φ, ω₁)` and `(φ, ω₂)` have identical
induced companion maps under `d^2_*`. -/
theorem ind₂_eq_of_isPhiCompatible {φ : ScalarTwoCochain F L} {ω₁ ω₂ : L → F}
    (h₁ : IsPhiCompatible p F φ ω₁) (h₂ : IsPhiCompatible p F φ ω₂) :
    (d₂Star p F L ⟨φ, ω₁, h₁⟩).map = (d₂Star p F L ⟨φ, ω₂, h₂⟩).map :=
  ind₂_of_twoCochain_eq rfl

/-- **Swap lemma**: if `(φ, ω) ∈ C^2_*(L)` and `φ = d^1(ψ)` with `ψ ∈ C^1(L)`, then
`(φ, ind^1(ψ)) = d^1_*(ψ) ∈ C^2_*(L)` has the same underlying `2`-cochain and the same induced
companion map `ind^2`. -/
theorem lemma_swap (x : TwoCochain p F L) (ψ : ScalarOneCochain F L)
    (hx : x.cochain = d₁Pos F L ψ) :
    (d₁Star p F L ψ).cochain = x.cochain ∧
      IsPhiCompatible p F x.cochain (ind₁ p F ψ) ∧
      ind₂ p F x.cochain = ind₂ p F (d₁Star p F L ψ).cochain ∧
      (d₂Star p F L x).map = (d₂Star p F L (d₁Star p F L ψ)).map := by
  have hco : (d₁Star p F L ψ).cochain = x.cochain := by
    rw [d₁Star_cochain, hx]
  refine ⟨hco, hx.symm ▸ isPhiCompatible_ind₁ p F ψ, ?_, ?_⟩
  · rw [hco]
  · exact ind₂_of_twoCochain_eq hco.symm

/-- Consequence of the swap lemma: any restricted `2`-cochain `x` whose underlying scalar
`2`-cochain is exact (`x.cochain = d^1(ψ)`) is a restricted `2`-cocycle (`d^2_*(x) = 0`) and
decomposes as `(0, f) + d^1_*(ψ)` for some `f ∈ Hom_Fr(L, F)`. -/
theorem lemma_swap_decomp (x : TwoCochain p F L) (ψ : ScalarOneCochain F L)
    (hx : x.cochain = d₁Pos F L ψ) :
    d₂Star p F L x = 0 ∧
      ∃ f : FrobeniusHom p F L F,
        x = TwoCochain.ofFrobeniusHom p F L f + d₁Star p F L ψ :=
  twoCochain_swap_of_d₁Pos p F L x ψ hx

end SwapLemma

/-! ### Hochschild Six-Term Exact Sequence and Connecting Homomorphism -/

section SixTermSequence

variable (p : ℕ) (F : Type*) [Fact p.Prime] [CommRing F] [CharP F p]
  (L : Type*) [LieRing L] [LieAlgebra F L] [LieAlgebra.Restricted p F L]

/-- **Hochschild's six-term exact sequence** for trivial coefficients:
`0 → H^1_*(L) → H^1(L) → Hom_Fr(L, F) → H^2_*(L) → H^2(L) →^Δ Hom_Fr(L, H^1(L))`
is exact at every term (for any restricted Lie algebra `L` free over `F`, in particular over any
field `F`). -/
theorem hochschild_six_term_exact [Module.Free F L] :
    LinearMap.ker (firstInclusion p F L) = ⊥ ∧
      LinearMap.range (firstInclusion p F L) = LinearMap.ker (firstToFrobenius p F L) ∧
      LinearMap.range (firstToFrobenius p F L) = LinearMap.ker (frobeniusToSecond p F L) ∧
      LinearMap.range (frobeniusToSecond p F L) = LinearMap.ker (secondForget p F L) ∧
      LinearMap.range (secondForget p F L) = LinearMap.ker (connectingDelta p F L) :=
  ⟨ker_firstInclusion p F L,
   range_firstInclusion_eq_ker_firstToFrobenius p F L,
   range_firstToFrobenius_eq_ker_frobeniusToSecond p F L,
   range_frobeniusToSecond_eq_ker_secondForget p F L,
   range_secondForget_eq_ker_connectingDelta p F L⟩

/-- Decoupled exact sequence when `⟨L^[p]⟩ ≤ [L, L]`: `H^1_*(L) ≃ H^1(L)` and
`0 → Hom_Fr(L, F) → H^2_*(L) → H^2(L) →^Δ Hom_Fr(L, H^1(L))` is exact. -/
theorem hochschild_decoupled_exact [Module.Free F L]
    (hp_le : pSpan p F L ≤ (LieAlgebra.derivedSeries F L 1).toSubmodule) :
    Function.Bijective (firstInclusion p F L) ∧
      Function.Injective (frobeniusToSecond p F L) ∧
      LinearMap.range (frobeniusToSecond p F L) = LinearMap.ker (secondForget p F L) ∧
      LinearMap.range (secondForget p F L) = LinearMap.ker (connectingDelta p F L) := by
  have hbij : Function.Bijective (firstInclusion p F L) := by
    have heq : (firstInclusion p F L : _ → _) = (firstInclusionEquiv p F L hp_le : _ → _) :=
      funext fun ψ ↦ (firstInclusionEquiv_apply p F L hp_le ψ).symm
    rw [heq]
    exact (firstInclusionEquiv p F L hp_le).bijective
  exact ⟨hbij,
    frobeniusToSecond_injective p F L hp_le,
    range_frobeniusToSecond_eq_ker_secondForget p F L,
    range_secondForget_eq_ker_connectingDelta p F L⟩

/-- Short exact sequence `0 → Hom_Fr(L, F) → H^2_*(L) → H^2(L) → 0` when both
`⟨L^[p]⟩ ≤ [L, L]` and `Δ = 0`. -/
theorem hochschild_short_exact_of_delta_zero [Module.Free F L]
    (hp_le : pSpan p F L ≤ (LieAlgebra.derivedSeries F L 1).toSubmodule)
    (hdelta : connectingDelta p F L = 0) :
    Function.Injective (frobeniusToSecond p F L) ∧
      LinearMap.range (frobeniusToSecond p F L) = LinearMap.ker (secondForget p F L) ∧
      Function.Surjective (secondForget p F L) :=
  ⟨frobeniusToSecond_injective p F L hp_le,
   range_frobeniusToSecond_eq_ker_secondForget p F L,
   secondForget_surjective p F L hdelta⟩

variable {p F L}

/-- Explicit formula for the connecting homomorphism `Δ : H^2(L) → Hom_Fr(L, H^1(L))` on a
`2`-cocycle `c : Z^2(L)`:
`Δ_[c](g)(h) = ind^2(c)(h, g) = c(h, g^[p]) - c([h, g, ..., g], g)`. -/
theorem connectingDelta_eq_ind₂ (c : ScalarTwoCocycle F L) (g h : L) :
    toDual F L
        (connectingDelta p F L
          (LieModule.Cohomology.secondCohomologyMk F L (TrivialLieModule F L F) c) g).1 h =
      ind₂ p F c.1 h g ∧
    ind₂ p F c.1 h g =
      eval₂ c.1 h (LieAlgebra.pMap p F g) - eval₂ c.1 (iterRightBracket h g (p - 1)) g :=
  ⟨connectingDelta_mk_apply p F L c g h, ind₂_def p F c.1 h g⟩

/-- For any restricted `2`-cochain `(φ, ω) ∈ C^2_*(L)` whose ordinary component `φ` is a
`2`-cocycle, the connecting homomorphism `Δ_[φ](g)(h)` agrees with `(d^2_*(φ, ω)).map h g`. -/
theorem connectingDelta_eq_d₂Star_map (x : TwoCochain p F L)
    (hc : x.cochain ∈ ScalarTwoCocycle F L) (g h : L) :
    toDual F L
        (connectingDelta p F L
          (LieModule.Cohomology.secondCohomologyMk F L (TrivialLieModule F L F)
            ⟨x.cochain, hc⟩) g).1 h =
      (d₂Star p F L x).map h g := by
  rw [connectingDelta_mk_apply, d₂Star_map]

end SixTermSequence

/-! ### Canonical Basis and Frobenius Dual Basis of `RestrictedHeisenberg` -/

section FrobeniusDualHeisenberg

variable (p : ℕ) (F : Type*) [CommRing F] (m : ℕ) (lam : Module.Dual F (Heisenberg F m))

/-- Canonical basis `{e_1, ..., e_{2m+1}}` of `RestrictedHeisenberg p F m lam`, transported from
`eBasis F m` along `(toHeisenbergEquiv p F m lam).symm`. -/
noncomputable def restrictedBasis :
    Module.Basis (Fin (2 * m + 1)) F (RestrictedHeisenberg p F m lam) :=
  (eBasis F m).map (toHeisenbergEquiv p F m lam).toLinearEquiv.symm

/-- Definitional expansion of `restrictedBasis`. -/
theorem restrictedBasis_def :
    restrictedBasis p F m lam =
      (eBasis F m).map (toHeisenbergEquiv p F m lam).toLinearEquiv.symm := by rfl

variable {p F m lam}

@[simp]
theorem restrictedBasis_apply (i : Fin (2 * m + 1)) :
    restrictedBasis p F m lam i = ofHeisenberg (eBasis F m i) := by
  rw [restrictedBasis_def, Module.Basis.map_apply]
  exact toHeisenbergEquiv_symm_apply (p := p) (lam := lam) (eBasis F m i)

@[simp]
theorem restrictedBasis_repr_apply (x : RestrictedHeisenberg p F m lam) (i : Fin (2 * m + 1)) :
    (restrictedBasis p F m lam).repr x i = coordEquiv F m x.toHeisenberg i := by
  rw [restrictedBasis_def, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change (eBasis F m).repr (toHeisenbergEquiv p F m lam x) i = coordEquiv F m x.toHeisenberg i
  rw [toHeisenbergEquiv_apply, eBasis_repr_apply]

variable (p F m lam)

/-- Explicit Frobenius dual basis `{ē^1, ..., ē^{2m+1}}` of
`Hom_Fr(RestrictedHeisenberg p F m lam, F)`, sending `∑ a_j e_j ↦ a_i^p`. -/
noncomputable def frobeniusDualBasis_heisenberg [Fact p.Prime] [CharP F p] :
    Module.Basis (Fin (2 * m + 1)) F (FrobeniusHom p F (RestrictedHeisenberg p F m lam) F) :=
  frobeniusDualBasis p F (restrictedBasis p F m lam)

/-- Definitional expansion of `frobeniusDualBasis_heisenberg`. -/
theorem frobeniusDualBasis_heisenberg_def [Fact p.Prime] [CharP F p] :
    frobeniusDualBasis_heisenberg p F m lam =
      frobeniusDualBasis p F (restrictedBasis p F m lam) := by rfl

variable {p F m lam}

@[simp]
theorem frobeniusDualBasis_heisenberg_apply [Fact p.Prime] [CharP F p] (i : Fin (2 * m + 1))
    (x : RestrictedHeisenberg p F m lam) :
    frobeniusDualBasis_heisenberg p F m lam i x = (coordEquiv F m x.toHeisenberg i) ^ p := by
  rw [frobeniusDualBasis_heisenberg_def, frobeniusDualBasis_apply, restrictedBasis_repr_apply]

@[simp]
theorem frobeniusDualBasis_heisenberg_repr_apply [Fact p.Prime] [CharP F p]
    (f : FrobeniusHom p F (RestrictedHeisenberg p F m lam) F) (i : Fin (2 * m + 1)) :
    (frobeniusDualBasis_heisenberg p F m lam).repr f i = f (ofHeisenberg (eBasis F m i)) := by
  rw [frobeniusDualBasis_heisenberg_def, frobeniusDualBasis_repr_apply, restrictedBasis_apply]

/-- Over a field `K` of prime characteristic `p`, the space of Frobenius homomorphisms
`Hom_Fr(h_m^λ, K)` has dimension `2m + 1`. -/
theorem finrank_frobeniusHom_heisenberg (p : ℕ) (K : Type*) [Fact p.Prime] [Field K] [CharP K p]
    (m : ℕ) (lam : Module.Dual K (Heisenberg K m)) :
    Module.finrank K (FrobeniusHom p K (RestrictedHeisenberg p K m lam) K) = 2 * m + 1 := by
  rw [Module.finrank_eq_card_basis (frobeniusDualBasis_heisenberg p K m lam), Fintype.card_fin]

end FrobeniusDualHeisenberg

end Papers.arxiv_2402_14249
