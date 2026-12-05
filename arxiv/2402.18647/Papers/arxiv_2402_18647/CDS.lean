module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.CDSDefs
import Papers.arxiv_2402_18647.StinespringContinuity

/-!
# Equivalence of CDQS and $f$-routing (Theorem 14) and CDS Rank Lower Bounds

Formalizes Theorem 14 (`thm:CDQSandfRouting`) and the resulting randomness lower bounds for
perfectly private and perfectly correct classical CDS (`main.tex` Eqs. L856–863) of
`arXiv:2402.18647`, Section 3.3.

## Main definitions

* `Papers.arxiv_2402_18647.NLQCProtocol.congrQ`: transport an NLQC protocol along an equivalence
  of input spaces `Q' ≃ Q`.
* `Papers.arxiv_2402_18647.fRoutingToCDQS`: CDQS protocol extracted from an `f`-routing protocol
  with identical resource state and message registers (Theorem 14, Part 1).
* `Papers.arxiv_2402_18647.cdqsToFRouting`: `f`-routing protocol constructed from a CDQS protocol
  by purifying the resource state and dilating Alice's and Bob's local channels via minimal Kraus
  representations (Theorem 14, Part 2).

## Main results

* `Papers.arxiv_2402_18647.fRouting_to_cdqs`: Theorem 14 Part 1 (`(ε₀, ε₁)`-diamond `f`-routing
  implies `ε₁`-correct and `2√ε₀`-secure CDQS).
* `Papers.arxiv_2402_18647.cdqs_to_fRouting`, `cdqsToFRouting_schmidtRank_le`,
  `cdqsToFRouting_msgCard_eq`, `cdqsToFRouting_msgQubits_le`, and `thm_cdqs_and_fRouting`:
  Theorem 14 Part 2 and full Theorem 14.
* `Papers.arxiv_2402_18647.ppCDSRandomness_ge_fRoutingCostZero`,
  `pcCDSRandomness_ge_fRoutingCostOne`, `ppCDSRandomness_ge_quarter_log_rank`,
  `pcCDSRandomness_ge_quarter_log_rank`: Section 3.3 CDS randomness lower bounds.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Helper: channel constructed from a rectangular isometry `W : Matrix (B × E) Q ℂ` -/

section IsometryChannelHelper

/-- Given a rectangular isometry `W : Matrix (B × E) Q ℂ` (`Wᴴ * W = 1`), the quantum channel
`Q → B` obtained by tracing out `E`, with `|E|` Kraus operators indexed by `Fintype.equivFin E`. -/
private noncomputable def channelOfBipartiteIsometry {Q B E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype E]
    (W : Matrix (B × E) Q ℂ) (hW : Wᴴ * W = 1) : QuantumChannel Q B where
  numKraus := Fintype.card E
  kraus idx :=
    let e := (Fintype.equivFin E).symm idx
    Matrix.of fun b q => W (b, e) q
  tracePreserving := by
    rw [← (Fintype.equivFin E).sum_comp]
    ext q₁ q₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Equiv.symm_apply_apply,
      of_apply]
    have h := congrFun (congrFun hW q₁) q₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right] at h
    simpa only [conjTranspose_apply] using h

private theorem apply_channelOfBipartiteIsometry {Q B E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype E]
    (W : Matrix (B × E) Q ℂ) (hW : Wᴴ * W = 1) (ρ : Matrix Q Q ℂ) :
    (channelOfBipartiteIsometry W hW).apply ρ =
      Cslib.Quantum.partialTraceRight (W * ρ * Wᴴ) := by
  rw [QuantumChannel.apply_eq]
  change ∑ idx : Fin (Fintype.card E), _ = _
  rw [← (Fintype.equivFin E).sum_comp]
  ext b₁ b₂
  simp only [Matrix.sum_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
    conjTranspose_apply, channelOfBipartiteIsometry, Equiv.symm_apply_apply, of_apply]

private noncomputable def channelOfBipartiteIsometry_compEquiv {Q B E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype E]
    (W : Matrix (B × E) Q ℂ) (hW : Wᴴ * W = 1) :
    Fin (channelOfBipartiteIsometry W hW).numKraus ≃ E :=
  (Fintype.equivFin E).symm

private theorem apply_complementaryChannel_channelOfBipartiteIsometry {Q B E : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (W : Matrix (B × E) Q ℂ) (hW : Wᴴ * W = 1) (ρ : Matrix Q Q ℂ) :
    ((ofEquiv (channelOfBipartiteIsometry_compEquiv W hW)).comp
        (channelOfBipartiteIsometry W hW).complementaryChannel).apply ρ =
      Cslib.Quantum.partialTraceLeft (W * ρ * Wᴴ) := by
  rw [apply_comp, apply_ofEquiv, apply_complementaryChannel]
  ext e₁ e₂
  rw [reindex_apply, submatrix_apply, Cslib.Quantum.partialTraceLeft_apply,
    Cslib.Quantum.partialTraceLeft_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, stinespringIsometry_apply]
  have hk : ∀ (e : E) (b : B) (q : Q),
      (channelOfBipartiteIsometry W hW).kraus
        ((channelOfBipartiteIsometry_compEquiv W hW).symm e) b q = W (b, e) q := fun e b q => by
    change W (b, (Fintype.equivFin E).symm ((Fintype.equivFin E) e)) q = W (b, e) q
    rw [Equiv.symm_apply_apply]
  simp only [hk]

end IsometryChannelHelper

private theorem reindex_kronecker_hermitian_sum {Q L R κ : Type*} [Fintype κ]
    (ρ : Matrix Q Q ℂ) (s : κ → ℝ) (HL : κ → Matrix L L ℂ) (HR : κ → Matrix R R ℂ) :
    reindex (Equiv.prodAssoc Q L R).symm (Equiv.prodAssoc Q L R).symm
        (ρ ⊗ₖ ∑ α, (s α : ℂ) • (HL α ⊗ₖ HR α)) =
      ∑ α, (s α : ℂ) • ((ρ ⊗ₖ HL α) ⊗ₖ HR α) := by
  ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun α _ => by ring

/-! ### Transporting an NLQC protocol along an equivalence `Q' ≃ Q` -/

section CongrQ

/-- Transport an NLQC protocol on input system `Q` along an equivalence `e : Q' ≃ Q`, preserving
the resource state, Schmidt rank, and all message registers. -/
@[expose] noncomputable def NLQCProtocol.congrQ {X Y Q Q' : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (P : NLQCProtocol X Y Q) (e : Q' ≃ Q) : NLQCProtocol X Y Q' where
  L := P.L
  R_E := P.R_E
  M₀ := P.M₀
  M₀' := P.M₀'
  M₁ := P.M₁
  M₁' := P.M₁'
  resource := P.resource
  resource_norm := P.resource_norm
  alice x := (P.alice x).comp (ofEquiv (e.prodCongr (Equiv.refl P.L)))
  bob y := P.bob y

theorem NLQCProtocol.resourceSchmidtRank_congrQ {X Y Q Q' : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (P : NLQCProtocol X Y Q) (e : Q' ≃ Q) :
    (P.congrQ e).resourceSchmidtRank = P.resourceSchmidtRank := by
  rw [NLQCProtocol.resourceSchmidtRank_eq, NLQCProtocol.resourceSchmidtRank_eq]
  rfl

theorem NLQCProtocol.entanglementCost_congrQ {X Y Q Q' : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (P : NLQCProtocol X Y Q) (e : Q' ≃ Q) :
    (P.congrQ e).entanglementCost = P.entanglementCost := by
  rw [NLQCProtocol.entanglementCost_eq, NLQCProtocol.entanglementCost_eq,
    NLQCProtocol.resourceSchmidtRank_congrQ]

private theorem NLQCProtocol.firstRoundChannel_congrQ {X Y Q Q' : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (P : NLQCProtocol X Y Q) (e : Q' ≃ Q) (x : X) (y : Y) (ρ : Matrix Q' Q' ℂ) :
    ((P.congrQ e).firstRoundChannel x y).apply ρ =
      ((P.firstRoundChannel x y).comp (ofEquiv e)).apply ρ := by
  rw [apply_comp, apply_ofEquiv, NLQCProtocol.apply_firstRoundChannel,
    NLQCProtocol.apply_firstRoundChannel, NLQCProtocol.apply_appendResourceChan,
    NLQCProtocol.apply_appendResourceChan]
  congr 1
  obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
  change (((P.alice x).comp (ofEquiv (e.prodCongr (Equiv.refl P.L)))).tensor (P.bob y)).apply
      (reindex (Equiv.prodAssoc Q' P.L P.R_E).symm (Equiv.prodAssoc Q' P.L P.R_E).symm
        (ρ ⊗ₖ pureState P.resource)) =
    ((P.alice x).tensor (P.bob y)).apply
      (reindex (Equiv.prodAssoc Q P.L P.R_E).symm (Equiv.prodAssoc Q P.L P.R_E).symm
        (reindex e e ρ ⊗ₖ pureState P.resource))
  rw [hdecomp, reindex_kronecker_hermitian_sum, reindex_kronecker_hermitian_sum, map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [map_smul, map_smul, apply_tensor_kronecker, apply_tensor_kronecker, apply_comp, apply_ofEquiv]
  congr 2

theorem isFRoutingDiamondCorrect_congrQ {X Y Q Q' : Type*}
    [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Q'] [DecidableEq Q'] [Nonempty Q']
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ ε₁ : ℝ}
    (e : Q' ≃ Q) (hP : IsFRoutingDiamondCorrect P f ε₀ ε₁) :
    IsFRoutingDiamondCorrect (P.congrQ e) f ε₀ ε₁ := by
  have hstep : ∀ {B : Type} [Fintype B] [DecidableEq B]
      (Φ : QuantumChannel Q B) (Φ' : QuantumChannel Q' B) (D : QuantumChannel B Q) {ε : ℝ},
      (∀ ρ, Φ'.apply ρ = (Φ.comp (ofEquiv e)).apply ρ) →
      diamondNormDiff (D.comp Φ) (QuantumChannel.id Q) ≤ ε →
      diamondNormDiff (((ofEquiv e.symm).comp D).comp Φ') (QuantumChannel.id Q') ≤ ε := by
    intro B _ _ Φ Φ' D ε hΦ hD
    have hL : ∀ ρ, (((ofEquiv e.symm).comp D).comp Φ').apply ρ =
        (((ofEquiv e.symm).comp (D.comp Φ)).comp (ofEquiv e)).apply ρ := fun ρ => by
      simp only [apply_comp, hΦ]
    have hR : ∀ ρ, (QuantumChannel.id Q').apply ρ =
        (((ofEquiv e.symm).comp (QuantumChannel.id Q)).comp (ofEquiv e)).apply ρ := fun ρ => by
      simp only [apply_comp, apply_id, apply_ofEquiv]
      ext a b
      simp [reindex_apply, submatrix_apply]
    rw [diamondNormDiff_congr_left hL, diamondNormDiff_comm, diamondNormDiff_congr_left hR,
      diamondNormDiff_comm]
    refine le_trans (diamondNormDiff_comp_right_le _ _ (ofEquiv e)) ?_
    exact le_trans (diamondNormDiff_comp_left_le (ofEquiv e.symm) _ _) hD
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨D, hD⟩ := hP.1 x y hxy
    have hA : ∀ ρ, ((P.congrQ e).firstRoundChannelAlice x y).apply ρ =
        ((P.firstRoundChannelAlice x y).comp (ofEquiv e)).apply ρ := fun ρ => by
      rw [NLQCProtocol.apply_firstRoundChannelAlice, apply_comp,
        NLQCProtocol.apply_firstRoundChannelAlice]
      exact congrArg Cslib.Quantum.partialTraceRight
        ((P.firstRoundChannel_congrQ e x y ρ).trans (apply_comp _ _ ρ))
    exact ⟨(ofEquiv e.symm).comp D, hstep (P.firstRoundChannelAlice x y)
      ((P.congrQ e).firstRoundChannelAlice x y) D hA hD⟩
  · obtain ⟨D, hD⟩ := hP.2 x y hxy
    have hB : ∀ ρ, ((P.congrQ e).firstRoundChannelBob x y).apply ρ =
        ((P.firstRoundChannelBob x y).comp (ofEquiv e)).apply ρ := fun ρ => by
      rw [NLQCProtocol.apply_firstRoundChannelBob, apply_comp,
        NLQCProtocol.apply_firstRoundChannelBob]
      exact congrArg Cslib.Quantum.partialTraceLeft
        ((P.firstRoundChannel_congrQ e x y ρ).trans (apply_comp _ _ ρ))
    exact ⟨(ofEquiv e.symm).comp D, hstep (P.firstRoundChannelBob x y)
      ((P.congrQ e).firstRoundChannelBob x y) D hB hD⟩

end CongrQ

/-! ### Theorem 14 Part 1: $f$-routing implies CDQS -/

section Theorem14Part1

/-- CDQS protocol obtained from an `f`-routing protocol `P` by having Alice and Bob send their
Bob-bound registers `M₀', M₁'` to the referee and trace out `M₀, M₁`, using the exact same
entangled resource state `pureState P.resource` and message spaces `M₀', M₁'`. -/
@[expose] noncomputable def fRoutingToCDQS {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : NLQCProtocol X Y Q) : CDQSProtocol X Y Q where
  L := P.L
  R_E := P.R_E
  M₀ := P.M₀'
  M₁ := P.M₁'
  resource := pureState P.resource
  resource_dm := isDensityMatrix_pureState P.resource_norm
  alice x := P.aliceToBob x
  bob y := P.bobToBob y

private theorem fRoutingToCDQS_channel_apply {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : NLQCProtocol X Y Q) (x : X) (y : Y) (ρ : Matrix Q Q ℂ) :
    ((fRoutingToCDQS P).channel x y).apply ρ = (P.firstRoundChannelBob x y).apply ρ := by
  obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
  rw [apply_firstRoundChannelBob_of_decomp P x y (fun α => (s α : ℂ)) HL HR hdecomp,
    CDQSProtocol.apply_channel, CDQSProtocol.apply_appendResourceChan]
  change ((P.aliceToBob x).tensor (P.bobToBob y)).apply
      (reindex (Equiv.prodAssoc Q P.L P.R_E).symm (Equiv.prodAssoc Q P.L P.R_E).symm
        (ρ ⊗ₖ pureState P.resource)) = _
  rw [hdecomp, reindex_kronecker_hermitian_sum, map_sum]
  refine sum_congr rfl fun α _ => by rw [map_smul, apply_tensor_kronecker]

/-- Joint bipartite Stinespring matrix built from local isometries `VA`, `VB` and resource `ψ`. -/
private def bipartiteStinespring {Q L R_E M₀ M₀' M₁ M₁' E_A E_B : Type*}
    [Fintype L] [Fintype R_E]
    (VA : Matrix ((M₀ × M₀') × E_A) (Q × L) ℂ) (VB : Matrix ((M₁ × M₁') × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × R_E)) :
    Matrix ((M₀ × M₁) × ((M₀' × M₁') × (E_A × E_B))) Q ℂ :=
  Matrix.of fun out q =>
    ∑ u : L × R_E, VA ((out.1.1, out.2.1.1), out.2.2.1) (q, u.1) *
      VB ((out.1.2, out.2.1.2), out.2.2.2) u.2 * ψ u

private theorem bipartiteStinespring_isometry {Q L R_E M₀ M₀' M₁ M₁' E_A E_B : Type*}
    [DecidableEq Q] [Fintype L] [DecidableEq L] [Fintype R_E] [DecidableEq R_E]
    [Fintype M₀] [Fintype M₀'] [Fintype M₁] [Fintype M₁'] [Fintype E_A] [Fintype E_B]
    (VA : Matrix ((M₀ × M₀') × E_A) (Q × L) ℂ) (VB : Matrix ((M₁ × M₁') × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × R_E))
    (hVA : VAᴴ * VA = 1) (hVB : VBᴴ * VB = 1) (hψ : ‖ψ‖ = 1) :
    (bipartiteStinespring VA VB ψ)ᴴ * bipartiteStinespring VA VB ψ = 1 := by
  let eOut : ((M₀ × M₁) × ((M₀' × M₁') × (E_A × E_B))) ≃
      (((M₀ × M₀') × E_A) × ((M₁ × M₁') × E_B)) :=
    { toFun := fun ⟨⟨m₀, m₁⟩, ⟨⟨m₀', m₁'⟩, ⟨eA, eB⟩⟩⟩ => ⟨⟨⟨m₀, m₀'⟩, eA⟩, ⟨⟨m₁, m₁'⟩, eB⟩⟩
      invFun := fun ⟨⟨⟨m₀, m₀'⟩, eA⟩, ⟨⟨m₁, m₁'⟩, eB⟩⟩ => ⟨⟨m₀, m₁⟩, ⟨⟨m₀', m₁'⟩, ⟨eA, eB⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  ext q₁ q₂
  rw [Matrix.mul_apply]
  refine (eOut.symm.sum_comp fun j =>
    (bipartiteStinespring VA VB ψ)ᴴ q₁ j * bipartiteStinespring VA VB ψ j q₂).symm.trans ?_
  simp only [conjTranspose_apply, bipartiteStinespring, of_apply, eOut, Equiv.coe_fn_symm_mk,
    Matrix.one_apply]
  have h1 : ∀ p : ((M₀ × M₀') × E_A) × ((M₁ × M₁') × E_B),
      star (∑ u₁ : L × R_E, VA p.1 (q₁, u₁.1) * VB p.2 u₁.2 * ψ u₁) *
        (∑ u₂ : L × R_E, VA p.1 (q₂, u₂.1) * VB p.2 u₂.2 * ψ u₂) =
      ∑ u₁ : L × R_E, ∑ u₂ : L × R_E,
        (star (VA p.1 (q₁, u₁.1)) * VA p.1 (q₂, u₂.1)) *
        (star (VB p.2 u₁.2) * VB p.2 u₂.2) * (star (ψ u₁) * ψ u₂) := fun p => by
    simp only [star_sum, star_mul', Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u₁ : L × R_E,
      ∑ p : ((M₀ × M₀') × E_A) × ((M₁ × M₁') × E_B), ∑ u₂ : L × R_E,
        (star (VA p.1 (q₁, u₁.1)) * VA p.1 (q₂, u₂.1)) *
        (star (VB p.2 u₁.2) * VB p.2 u₂.2) * (star (ψ u₁) * ψ u₂) =
      ∑ u₂ : L × R_E,
        ((VAᴴ * VA) (q₁, u₁.1) (q₂, u₂.1) * (VBᴴ * VB) u₁.2 u₂.2) *
          (star (ψ u₁) * ψ u₂) := fun u₁ => by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u₂ _ => ?_
    rw [← Finset.sum_mul, Fintype.sum_prod_type]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_apply, conjTranspose_apply]
  simp_rw [h2, hVA, hVB, Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    have hcoll : ∀ u₁ : L × R_E,
        ∑ u₂ : L × R_E,
          ((if (q₁, u₁.1) = (q₁, u₂.1) then (1 : ℂ) else 0) * if u₁.2 = u₂.2 then 1 else 0) *
            (star (ψ u₁) * ψ u₂) =
        ψ u₁ * star (ψ u₁) := fun u₁ => by
      rw [Finset.sum_eq_single u₁]
      · simp [mul_comm]
      · intro u₂ _ hu₂
        by_cases h1 : u₁.1 = u₂.1
        · have h2 : u₁.2 ≠ u₂.2 := fun h2 => hu₂ (Prod.ext h1 h2).symm
          simp [h2]
        · have h1' : (q₁, u₁.1) ≠ (q₁, u₂.1) := fun h => h1 (Prod.mk.inj h).2
          simp [h1']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hcoll]
    have hnorm : inner ℂ ψ ψ = 1 := by
      simp [hψ]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnorm
    simpa [dotProduct] using hnorm
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
    have hne : (q₁, u₁.1) ≠ (q₂, u₂.1) := fun h => hq (Prod.mk.inj h).1
    simp [hne]

private theorem bipartiteStinespring_partialTraceRight
    {Q L R_E M₀ M₀' M₁ M₁' E_A E_B κ : Type*}
    [Fintype Q] [Fintype L] [Fintype R_E]
    [Fintype M₀'] [Fintype M₁'] [Fintype E_A] [Fintype E_B] [Fintype κ]
    (VA : Matrix ((M₀ × M₀') × E_A) (Q × L) ℂ) (VB : Matrix ((M₁ × M₁') × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × R_E)) (ρ : Matrix Q Q ℂ)
    (c : κ → ℂ) (HL : κ → Matrix L L ℂ) (HR : κ → Matrix R_E R_E ℂ)
    (hdecomp : pureState ψ = ∑ α : κ, c α • (HL α ⊗ₖ HR α))
    (m₀ n₀ : M₀) (m₁ n₁ : M₁) :
    Cslib.Quantum.partialTraceRight
        (bipartiteStinespring VA VB ψ * ρ * (bipartiteStinespring VA VB ψ)ᴴ)
        (m₀, m₁) (n₀, n₁) =
      ∑ α : κ, c α *
        ((∑ pA : M₀' × E_A,
            (VA * (ρ ⊗ₖ HL α) * VAᴴ) ((m₀, pA.1), pA.2) ((n₀, pA.1), pA.2)) *
          (∑ pB : M₁' × E_B,
            (VB * HR α * VBᴴ) ((m₁, pB.1), pB.2) ((n₁, pB.1), pB.2))) := by
  let eEnv : ((M₀' × M₁') × (E_A × E_B)) ≃ ((M₀' × E_A) × (M₁' × E_B)) :=
    { toFun := fun ⟨⟨m₀', m₁'⟩, ⟨eA, eB⟩⟩ => ⟨⟨m₀', eA⟩, ⟨m₁', eB⟩⟩
      invFun := fun ⟨⟨m₀', eA⟩, ⟨m₁', eB⟩⟩ => ⟨⟨m₀', m₁'⟩, ⟨eA, eB⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hps : ∀ u₁ u₂ : L × R_E,
      ψ u₁ * star (ψ u₂) = ∑ α : κ, c α * (HL α u₁.1 u₂.1 * HR α u₁.2 u₂.2) := fun u₁ u₂ => by
    have h := congrFun (congrFun hdecomp u₁) u₂
    simpa only [pureState_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      kroneckerMap_apply] using h
  rw [Cslib.Quantum.partialTraceRight_apply]
  refine (eEnv.symm.sum_comp fun k =>
    (bipartiteStinespring VA VB ψ * ρ * (bipartiteStinespring VA VB ψ)ᴴ)
      ((m₀, m₁), k) ((n₀, n₁), k)).symm.trans ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, bipartiteStinespring, of_apply, eEnv,
    Equiv.coe_fn_symm_mk]
  have hL : ∀ p : (M₀' × E_A) × (M₁' × E_B),
      ∑ q₂ : Q,
        (∑ q₁ : Q,
          (∑ u₁ : L × R_E, VA ((m₀, p.1.1), p.1.2) (q₁, u₁.1) *
            VB ((m₁, p.2.1), p.2.2) u₁.2 * ψ u₁) * ρ q₁ q₂) *
        star (∑ u₂ : L × R_E, VA ((n₀, p.1.1), p.1.2) (q₂, u₂.1) *
          VB ((n₁, p.2.1), p.2.2) u₂.2 * ψ u₂) =
      ∑ v₁ : Q × (L × R_E), ∑ v₂ : Q × (L × R_E),
        (VA ((m₀, p.1.1), p.1.2) (v₁.1, v₁.2.1) * ρ v₁.1 v₂.1 *
          star (VA ((n₀, p.1.1), p.1.2) (v₂.1, v₂.2.1))) *
        (VB ((m₁, p.2.1), p.2.2) v₁.2.2 * star (VB ((n₁, p.2.1), p.2.2) v₂.2.2)) *
        (ψ v₁.2 * star (ψ v₂.2)) := fun p => by
    simp only [Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r₁ _ => sum_congr rfl fun q₂ _ => sum_congr rfl fun l₂ _ =>
      sum_congr rfl fun r₂ _ => by ring
  conv_lhs => simp only [hL, hps, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap1 : ∀ v₁ : Q × (L × R_E),
      ∑ p : (M₀' × E_A) × (M₁' × E_B), ∑ v₂ : Q × (L × R_E), ∑ α : κ,
        (VA ((m₀, p.1.1), p.1.2) (v₁.1, v₁.2.1) * ρ v₁.1 v₂.1 *
          star (VA ((n₀, p.1.1), p.1.2) (v₂.1, v₂.2.1))) *
        (VB ((m₁, p.2.1), p.2.2) v₁.2.2 * star (VB ((n₁, p.2.1), p.2.2) v₂.2.2)) *
        (c α * (HL α v₁.2.1 v₂.2.1 * HR α v₁.2.2 v₂.2.2)) =
      ∑ α : κ, ∑ v₂ : Q × (L × R_E), ∑ p : (M₀' × E_A) × (M₁' × E_B),
        (VA ((m₀, p.1.1), p.1.2) (v₁.1, v₁.2.1) * ρ v₁.1 v₂.1 *
          star (VA ((n₀, p.1.1), p.1.2) (v₂.1, v₂.2.1))) *
        (VB ((m₁, p.2.1), p.2.2) v₁.2.2 * star (VB ((n₁, p.2.1), p.2.2) v₂.2.2)) *
        (c α * (HL α v₁.2.1 v₂.2.1 * HR α v₁.2.2 v₂.2.2)) := fun v₁ => by
    rw [Finset.sum_comm]
    conv_lhs => enter [2, v₂]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α _ => ?_
  have hRHS :
      c α *
        ((∑ pA : M₀' × E_A,
            ∑ x₂ : Q × L, (∑ x₁ : Q × L, VA ((m₀, pA.1), pA.2) x₁ *
              (ρ x₁.1 x₂.1 * HL α x₁.2 x₂.2)) * star (VA ((n₀, pA.1), pA.2) x₂)) *
          (∑ pB : M₁' × E_B,
            ∑ r₂ : R_E, (∑ r₁ : R_E, VB ((m₁, pB.1), pB.2) r₁ * HR α r₁ r₂) *
              star (VB ((n₁, pB.1), pB.2) r₂))) =
      ∑ v₁ : Q × (L × R_E), ∑ v₂ : Q × (L × R_E), ∑ p : (M₀' × E_A) × (M₁' × E_B),
        (VA ((m₀, p.1.1), p.1.2) (v₁.1, v₁.2.1) * ρ v₁.1 v₂.1 *
          star (VA ((n₀, p.1.1), p.1.2) (v₂.1, v₂.2.1))) *
        (VB ((m₁, p.2.1), p.2.2) v₁.2.2 * star (VB ((n₁, p.2.1), p.2.2) v₂.2.2)) *
        (c α * (HL α v₁.2.1 v₂.2.1 * HR α v₁.2.2 v₂.2.2)) := by
    have hA_exp :
        (∑ pA : M₀' × E_A,
          ∑ x₂ : Q × L, (∑ x₁ : Q × L, VA ((m₀, pA.1), pA.2) x₁ *
            (ρ x₁.1 x₂.1 * HL α x₁.2 x₂.2)) * star (VA ((n₀, pA.1), pA.2) x₂)) =
        ∑ x₁ : Q × L, ∑ x₂ : Q × L, ∑ pA : M₀' × E_A,
          VA ((m₀, pA.1), pA.2) x₁ * ρ x₁.1 x₂.1 * HL α x₁.2 x₂.2 *
            star (VA ((n₀, pA.1), pA.2) x₂) := by
      have h1' : ∀ pA : M₀' × E_A,
          ∑ x₂ : Q × L, (∑ x₁ : Q × L, VA ((m₀, pA.1), pA.2) x₁ *
            (ρ x₁.1 x₂.1 * HL α x₁.2 x₂.2)) * star (VA ((n₀, pA.1), pA.2) x₂) =
          ∑ x₁ : Q × L, ∑ x₂ : Q × L,
            VA ((m₀, pA.1), pA.2) x₁ * ρ x₁.1 x₂.1 * HL α x₁.2 x₂.2 *
              star (VA ((n₀, pA.1), pA.2) x₂) := fun pA => by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => by ring
      simp_rw [h1']
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x₁ _ => Finset.sum_comm
    have hB_exp :
        (∑ pB : M₁' × E_B,
          ∑ r₂ : R_E, (∑ r₁ : R_E, VB ((m₁, pB.1), pB.2) r₁ * HR α r₁ r₂) *
            star (VB ((n₁, pB.1), pB.2) r₂)) =
        ∑ r₁ : R_E, ∑ r₂ : R_E, ∑ pB : M₁' × E_B,
          VB ((m₁, pB.1), pB.2) r₁ * HR α r₁ r₂ * star (VB ((n₁, pB.1), pB.2) r₂) := by
      have h1' : ∀ pB : M₁' × E_B,
          ∑ r₂ : R_E, (∑ r₁ : R_E, VB ((m₁, pB.1), pB.2) r₁ * HR α r₁ r₂) *
            star (VB ((n₁, pB.1), pB.2) r₂) =
          ∑ r₁ : R_E, ∑ r₂ : R_E,
            VB ((m₁, pB.1), pB.2) r₁ * HR α r₁ r₂ * star (VB ((n₁, pB.1), pB.2) r₂) := fun pB => by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
      simp_rw [h1']
      rw [Finset.sum_comm]
      refine sum_congr rfl fun r₁ _ => Finset.sum_comm
    rw [hA_exp, hB_exp]
    conv_lhs =>
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      enter [2, x₁]
      conv => enter [2, x₂]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      enter [2, r₁, 2, x₂]
      rw [Finset.sum_comm]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [Fintype.sum_prod_type]
      enter [2, q₁]
      rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q₁ _ => sum_congr rfl fun l₁ _ => sum_congr rfl fun r₁ _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [Fintype.sum_prod_type]
      enter [2, q₂]
      rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q₂ _ => sum_congr rfl fun l₂ _ => sum_congr rfl fun r₂ _ => ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun pA _ => sum_congr rfl fun pB _ => by ring
  simpa only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply] using hRHS.symm

private theorem bipartiteStinespring_partialTraceLeft_right
    {Q L R_E M₀ M₀' M₁ M₁' E_A E_B κ : Type*}
    [Fintype Q] [Fintype L] [Fintype R_E]
    [Fintype M₀] [Fintype M₁] [Fintype E_A] [Fintype E_B] [Fintype κ]
    (VA : Matrix ((M₀ × M₀') × E_A) (Q × L) ℂ) (VB : Matrix ((M₁ × M₁') × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × R_E)) (ρ : Matrix Q Q ℂ)
    (c : κ → ℂ) (HL : κ → Matrix L L ℂ) (HR : κ → Matrix R_E R_E ℂ)
    (hdecomp : pureState ψ = ∑ α : κ, c α • (HL α ⊗ₖ HR α))
    (m₀' n₀' : M₀') (m₁' n₁' : M₁') :
    Cslib.Quantum.partialTraceRight
        (Cslib.Quantum.partialTraceLeft
          (bipartiteStinespring VA VB ψ * ρ * (bipartiteStinespring VA VB ψ)ᴴ))
        (m₀', m₁') (n₀', n₁') =
      ∑ α : κ, c α *
        ((∑ pA : M₀ × E_A,
            (VA * (ρ ⊗ₖ HL α) * VAᴴ) ((pA.1, m₀'), pA.2) ((pA.1, n₀'), pA.2)) *
          (∑ pB : M₁ × E_B,
            (VB * HR α * VBᴴ) ((pB.1, m₁'), pB.2) ((pB.1, n₁'), pB.2))) := by
  let VA' : Matrix ((M₀' × M₀) × E_A) (Q × L) ℂ :=
    Matrix.of fun p ql => VA ((p.1.2, p.1.1), p.2) ql
  let VB' : Matrix ((M₁' × M₁) × E_B) R_E ℂ :=
    Matrix.of fun p r => VB ((p.1.2, p.1.1), p.2) r
  have hswap :
      Cslib.Quantum.partialTraceRight
        (Cslib.Quantum.partialTraceLeft
          (bipartiteStinespring VA VB ψ * ρ * (bipartiteStinespring VA VB ψ)ᴴ))
        (m₀', m₁') (n₀', n₁') =
      Cslib.Quantum.partialTraceRight
        (bipartiteStinespring VA' VB' ψ * ρ * (bipartiteStinespring VA' VB' ψ)ᴴ)
        (m₀', m₁') (n₀', n₁') := by
    rw [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceRight_apply]
    simp only [Cslib.Quantum.partialTraceLeft_apply, Fintype.sum_prod_type]
    let e4 : ((E_A × E_B) × (M₀ × M₁)) ≃ ((M₀ × M₁) × (E_A × E_B)) := Equiv.prodComm _ _
    have h := e4.sum_comp fun t : (M₀ × M₁) × (E_A × E_B) =>
      (bipartiteStinespring VA' VB' ψ * ρ * (bipartiteStinespring VA' VB' ψ)ᴴ)
        ((m₀', m₁'), t) ((n₀', n₁'), t)
    simp only [Fintype.sum_prod_type, e4, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
    rw [← h]
    refine sum_congr rfl fun eA _ => sum_congr rfl fun eB _ => sum_congr rfl fun m₀ _ =>
      sum_congr rfl fun m₁ _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, bipartiteStinespring, VA', VB', of_apply]
  rw [hswap, bipartiteStinespring_partialTraceRight VA' VB' ψ ρ c HL HR hdecomp m₀' n₀' m₁' n₁']
  rfl

/-- **Theorem 14 (Part 1, `thm:CDQSandfRouting`)**: an `(ε₀, ε₁)`-diamond-correct `f`-routing
protocol `P` yields an `ε₁`-correct and `2√ε₀`-secure CDQS protocol `fRoutingToCDQS P` using the
exact same entangled resource state and message registers (`M₀'`, `M₁'`). -/
theorem fRouting_to_cdqs {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {P : NLQCProtocol X Y Q} {f : X × Y → Bool} {ε₀ ε₁ : ℝ}
    (hP : IsFRoutingDiamondCorrect P f ε₀ ε₁) :
    IsCDQSCorrect (fRoutingToCDQS P) f ε₁ ∧
      IsCDQSSecure (fRoutingToCDQS P) f (2 * Real.sqrt ε₀) := by
  constructor
  · -- `ε₁`-correctness on `f (x, y) = true`: `channel x y = firstRoundChannelBob x y`.
    intro x y hxy
    obtain ⟨D, hD⟩ := hP.2 x y hxy
    refine ⟨D, ?_⟩
    let Φ : QuantumChannel Q P.M' := (fRoutingToCDQS P).channel x y
    change (D.comp Φ).diamondNormDiff (QuantumChannel.id Q) ≤ ε₁
    have hEq : ∀ ρ, (D.comp Φ).apply ρ = (D.comp (P.firstRoundChannelBob x y)).apply ρ :=
      fun ρ => by
        rw [apply_comp, apply_comp]
        exact congrArg D.apply (fRoutingToCDQS_channel_apply P x y ρ)
    rwa [diamondNormDiff_congr_left hEq]
  · -- `2√ε₀`-security on `f (x, y) = false`: KSW privacy from Alice's `ε₀`-recovery.
    intro x y hxy
    obtain ⟨D_A, hD_A⟩ := hP.1 x y hxy
    let W := bipartiteStinespring (P.alice x).stinespringIsometry (P.bob y).stinespringIsometry
      P.resource
    have hW : Wᴴ * W = 1 :=
      bipartiteStinespring_isometry _ _ P.resource
        (P.alice x).stinespringIsometry_conjTranspose_mul
        (P.bob y).stinespringIsometry_conjTranspose_mul P.resource_norm
    let ΦA' : QuantumChannel Q (P.M₀ × P.M₁) := channelOfBipartiteIsometry W hW
    have hΦA'_eq : ∀ ρ : Matrix Q Q ℂ, ΦA'.apply ρ = (P.firstRoundChannelAlice x y).apply ρ := by
      intro ρ
      rw [apply_channelOfBipartiteIsometry]
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
      rw [apply_firstRoundChannelAlice_of_decomp P x y (fun α => (s α : ℂ)) HL HR hdecomp]
      ext ⟨m₀, m₁⟩ ⟨n₀, n₁⟩
      rw [bipartiteStinespring_partialTraceRight _ _ _ ρ _ HL HR hdecomp m₀ n₀ m₁ n₁,
        Matrix.sum_apply]
      refine sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      congr 1
      congr 1
      · rw [NLQCProtocol.apply_aliceToAlice, ← partialTraceRight_stinespring (P.alice x)]
        let XA := (P.alice x).stinespringIsometry * (ρ ⊗ₖ HL α) * (P.alice x).stinespringIsometryᴴ
        change ∑ pA : P.M₀' × Fin (P.alice x).numKraus, XA ((m₀, pA.1), pA.2) ((n₀, pA.1), pA.2) =
          Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceRight XA) m₀ n₀
        simp only [Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
      · rw [NLQCProtocol.apply_bobToAlice, ← partialTraceRight_stinespring (P.bob y)]
        let XB := (P.bob y).stinespringIsometry * HR α * (P.bob y).stinespringIsometryᴴ
        change ∑ pB : P.M₁' × Fin (P.bob y).numKraus, XB ((m₁, pB.1), pB.2) ((n₁, pB.1), pB.2) =
          Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceRight XB) m₁ n₁
        simp only [Cslib.Quantum.partialTraceRight_apply, Fintype.sum_prod_type]
    have hD_A' : diamondNormDiff (D_A.comp ΦA') (QuantumChannel.id Q) ≤ ε₀ := by
      have hEq : ∀ ρ, (D_A.comp ΦA').apply ρ = (D_A.comp (P.firstRoundChannelAlice x y)).apply ρ :=
        fun ρ => by simp only [apply_comp, hΦA'_eq]
      rwa [diamondNormDiff_congr_left hEq]
    obtain ⟨ω, hω_dm, hω_close⟩ := exists_constChan_complementary_close ΦA' D_A hD_A'
    let TrE : QuantumChannel (Fin ΦA'.numKraus) (P.M₀' × P.M₁') :=
      (partialTraceRightChan (P.M₀' × P.M₁')
        (Fin (P.alice x).numKraus × Fin (P.bob y).numKraus)).comp
        (ofEquiv (channelOfBipartiteIsometry_compEquiv W hW))
    let Φ_cdqs : QuantumChannel Q (P.M₀' × P.M₁') := (fRoutingToCDQS P).channel x y
    have hTrE_eq : ∀ ρ : Matrix Q Q ℂ,
        (TrE.comp ΦA'.complementaryChannel).apply ρ = Φ_cdqs.apply ρ := by
      intro ρ
      refine Eq.trans ?_ (fRoutingToCDQS_channel_apply P x y ρ).symm
      have h1 : (TrE.comp ΦA'.complementaryChannel).apply ρ =
          Cslib.Quantum.partialTraceRight (Cslib.Quantum.partialTraceLeft (W * ρ * Wᴴ)) := by
        dsimp only [TrE]
        rw [apply_comp, apply_comp, apply_partialTraceRightChan, ← apply_comp,
          apply_complementaryChannel_channelOfBipartiteIsometry W hW]
      rw [h1]
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ := exists_hermitian_tensor_decomp P.resource
      rw [apply_firstRoundChannelBob_of_decomp P x y (fun α => (s α : ℂ)) HL HR hdecomp]
      ext ⟨m₀', m₁'⟩ ⟨n₀', n₁'⟩
      rw [bipartiteStinespring_partialTraceLeft_right _ _ _ ρ _ HL HR hdecomp m₀' n₀' m₁' n₁',
        Matrix.sum_apply]
      refine sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      congr 1
      congr 1
      · rw [NLQCProtocol.apply_aliceToBob, ← partialTraceRight_stinespring (P.alice x)]
        let XA := (P.alice x).stinespringIsometry * (ρ ⊗ₖ HL α) * (P.alice x).stinespringIsometryᴴ
        change ∑ pA : P.M₀ × Fin (P.alice x).numKraus, XA ((pA.1, m₀'), pA.2) ((pA.1, n₀'), pA.2) =
          Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight XA) m₀' n₀'
        simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
          Fintype.sum_prod_type]
      · rw [NLQCProtocol.apply_bobToBob, ← partialTraceRight_stinespring (P.bob y)]
        let XB := (P.bob y).stinespringIsometry * HR α * (P.bob y).stinespringIsometryᴴ
        change ∑ pB : P.M₁ × Fin (P.bob y).numKraus, XB ((pB.1, m₁'), pB.2) ((pB.1, n₁'), pB.2) =
          Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight XB) m₁' n₁'
        simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
          Fintype.sum_prod_type]
    let σ := TrE.apply ω
    have hσ_dm : IsDensityMatrix σ := TrE.isDensityMatrix_apply hω_dm
    have hconst : ∀ ρ : Matrix Q Q ℂ,
        (TrE.comp (constChan Q ω hω_dm)).apply ρ = (constChan Q σ hσ_dm).apply ρ := fun ρ => by
      rw [apply_comp, apply_constChan, apply_constChan, map_smul]
    refine ⟨σ, hσ_dm, ?_⟩
    have hpost := diamondNormDiff_comp_left_le TrE ΦA'.complementaryChannel (constChan Q ω hω_dm)
    change (constChan Q σ hσ_dm).diamondNormDiff Φ_cdqs ≤ 2 * Real.sqrt ε₀
    rw [diamondNormDiff_congr_left hTrE_eq, diamondNormDiff_comm,
      diamondNormDiff_congr_left hconst] at hpost
    exact le_trans hpost hω_close

end Theorem14Part1

/-! ### Theorem 14 Part 2: CDQS implies $f$-routing -/

section Theorem14Part2

/-- Canonical purification of a bipartite density matrix `ρ` on `L × R_E` into
`L × (R_E × (L × R_E))` using `S := CFC.sqrt ρ`, having Schmidt rank `≤ |L|`. -/
noncomputable def purifyBipartite {L R_E : Type*}
    [Fintype L] [DecidableEq L] [Fintype R_E] [DecidableEq R_E]
    (ρ : Matrix (L × R_E) (L × R_E) ℂ) : EuclideanSpace ℂ (L × (R_E × (L × R_E))) :=
  WithLp.toLp 2 fun t => CFC.sqrt ρ (t.1, t.2.1) t.2.2

theorem purifyBipartite_norm {L R_E : Type*}
    [Fintype L] [DecidableEq L] [Fintype R_E] [DecidableEq R_E]
    {ρ : Matrix (L × R_E) (L × R_E) ℂ} (hρ : IsDensityMatrix ρ) :
    ‖purifyBipartite ρ‖ = 1 := by
  let S := CFC.sqrt ρ
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hinner : inner ℂ (purifyBipartite ρ) (purifyBipartite ρ) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h1 : WithLp.ofLp (purifyBipartite ρ) ⬝ᵥ star (WithLp.ofLp (purifyBipartite ρ)) =
        (S * Sᴴ).trace := by
      simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        conjTranspose_apply, Fintype.sum_prod_type, purifyBipartite, S]
    rw [h1, hSh, hSsq, hρ.trace_eq_one]
  have hsq : ‖purifyBipartite ρ‖ ^ 2 = 1 := by
    have hre : (inner ℂ (purifyBipartite ρ) (purifyBipartite ρ)).re = 1 := by
      rw [hinner]; exact Complex.one_re
    rw [← hre]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (purifyBipartite ρ)
  nlinarith [norm_nonneg (purifyBipartite ρ)]

private theorem purifyBipartite_mul_star_sum {L R_E : Type*}
    [Fintype L] [DecidableEq L] [Fintype R_E] [DecidableEq R_E]
    {ρ : Matrix (L × R_E) (L × R_E) ℂ} (hρ : IsDensityMatrix ρ)
    (l₁ l₂ : L) (r₁ r₂ : R_E) :
    ∑ p : L × R_E, purifyBipartite ρ (l₁, (r₁, p)) * star (purifyBipartite ρ (l₂, (r₂, p))) =
      ρ (l₁, r₁) (l₂, r₂) := by
  let S := CFC.sqrt ρ
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have h := congrFun (congrFun (hSh.symm ▸ hSsq : S * Sᴴ = ρ) (l₁, r₁)) (l₂, r₂)
  simpa only [Matrix.mul_apply, conjTranspose_apply, purifyBipartite, S] using h

/-- `f`-routing protocol constructed from a CDQS protocol `C` by purifying `C.resource` onto
`C.L × (C.R_E × (C.L × C.R_E))` and dilating `C.alice x` and `C.bob y` via minimal Kraus
isometries (`minimalKraus`). Alice keeps `E_A` and sends `C.M₀` to Bob; Bob keeps `C.M₁` and sends
`E_B × (C.L × C.R_E)` to Alice. -/
@[expose] noncomputable def cdqsToFRouting {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) : NLQCProtocol X Y Q where
  L := C.L
  R_E := C.R_E × (C.L × C.R_E)
  M₀ := Fin (Fintype.card C.M₀ * Fintype.card (Q × C.L))
  M₀' := C.M₀
  M₁ := Fin (Fintype.card C.M₁ * Fintype.card C.R_E) × (C.L × C.R_E)
  M₁' := C.M₁
  resource := purifyBipartite C.resource
  resource_norm := purifyBipartite_norm C.resource_dm
  alice x :=
    let ΦA := (C.alice x).minimalKraus
    let eA : (C.M₀ × Fin ΦA.numKraus) ≃
        (Fin (Fintype.card C.M₀ * Fintype.card (Q × C.L)) × C.M₀) :=
      (Equiv.prodComm C.M₀ (Fin ΦA.numKraus)).trans
        ((finCongr (minimalKraus_numKraus (C.alice x))).prodCongr (Equiv.refl C.M₀))
    (ofEquiv eA).comp (ofIsometry ΦA.stinespringIsometry ΦA.stinespringIsometry_conjTranspose_mul)
  bob y :=
    let ΦB := (C.bob y).minimalKraus
    let eB : ((C.M₁ × Fin ΦB.numKraus) × (C.L × C.R_E)) ≃
        ((Fin (Fintype.card C.M₁ * Fintype.card C.R_E) × (C.L × C.R_E)) × C.M₁) :=
      { toFun := fun ⟨⟨m₁, e⟩, p⟩ => ⟨⟨finCongr (minimalKraus_numKraus (C.bob y)) e, p⟩, m₁⟩
        invFun := fun ⟨⟨e, p⟩, m₁⟩ => ⟨⟨m₁, (finCongr (minimalKraus_numKraus (C.bob y))).symm e⟩, p⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
    (ofEquiv eB).comp
      ((ofIsometry ΦB.stinespringIsometry ΦB.stinespringIsometry_conjTranspose_mul).tensor
        (QuantumChannel.id (C.L × C.R_E)))

/-- The Schmidt rank of `cdqsToFRouting C` is at most `|C.L|`
(hence entanglement cost `≤ log₂ |C.L|`). -/
theorem cdqsToFRouting_schmidtRank_le {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) :
    (cdqsToFRouting C).resourceSchmidtRank ≤ Fintype.card C.L := by
  rw [NLQCProtocol.resourceSchmidtRank_eq, schmidtRank_eq_rank_coefficients]
  exact Matrix.rank_le_card_height _

/-- Entanglement cost of `cdqsToFRouting C` is at most `log₂ |C.L|` (`n_E` qubits). -/
theorem cdqsToFRouting_entanglementCost_le {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) :
    (cdqsToFRouting C).entanglementCost ≤ Real.logb 2 (Fintype.card C.L : ℝ) := by
  rw [NLQCProtocol.entanglementCost_eq]
  refine Real.logb_le_logb_of_le one_lt_two
    (Nat.cast_pos.mpr (cdqsToFRouting C).resourceSchmidtRank_pos) ?_
  exact_mod_cast cdqsToFRouting_schmidtRank_le C

/-- Exact cardinality of the sent message registers `M₀' × M₁` of `cdqsToFRouting C`:
`|M₀'| · |M₁| = |C.M₀| · |C.M₁| · |C.L| · |C.R_E|^2`. -/
theorem cdqsToFRouting_msgCard_eq {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) :
    Fintype.card ((cdqsToFRouting C).M₀' × (cdqsToFRouting C).M₁) =
      Fintype.card C.M₀ * Fintype.card C.M₁ * Fintype.card C.L * (Fintype.card C.R_E) ^ 2 := by
  change Fintype.card (C.M₀ × (Fin (Fintype.card C.M₁ * Fintype.card C.R_E) × (C.L × C.R_E))) = _
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Sent message qubit bound in Theorem 14: if `log₂ (|C.M₀|·|C.M₁|) ≤ n_M` and
`log₂ |C.L|, log₂ |C.R_E| ≤ n_E` (`0 ≤ n_M, n_E`), then `cdqsToFRouting C` sends at most
`n_M + 3 n_E ≤ 4 (n_M + n_E)` qubits of message. -/
theorem cdqsToFRouting_msgQubits_le {X Y Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : CDQSProtocol X Y Q) {n_M n_E : ℝ} (hnM : 0 ≤ n_M) (hnE : 0 ≤ n_E)
    (hM_pos : 0 < Fintype.card (C.M₀ × C.M₁))
    (hL_pos : 0 < Fintype.card C.L) (hR_pos : 0 < Fintype.card C.R_E)
    (hM : Real.logb 2 (Fintype.card (C.M₀ × C.M₁) : ℝ) ≤ n_M)
    (hL : Real.logb 2 (Fintype.card C.L : ℝ) ≤ n_E)
    (hR : Real.logb 2 (Fintype.card C.R_E : ℝ) ≤ n_E) :
    Real.logb 2 (Fintype.card ((cdqsToFRouting C).M₀' × (cdqsToFRouting C).M₁) : ℝ) ≤
      4 * (n_M + n_E) := by
  rw [cdqsToFRouting_msgCard_eq]
  have hM_ne : ((Fintype.card C.M₀ * Fintype.card C.M₁ : ℕ) : ℝ) ≠ 0 := by
    rw [← Fintype.card_prod]; exact (Nat.cast_pos.mpr hM_pos).ne'
  have hL_ne : (Fintype.card C.L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
  have hR_ne : (Fintype.card C.R_E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR_pos).ne'
  have hR2_ne : ((Fintype.card C.R_E : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hR_ne
  have hcast : ((Fintype.card C.M₀ * Fintype.card C.M₁ * Fintype.card C.L *
      (Fintype.card C.R_E) ^ 2 : ℕ) : ℝ) =
      ((Fintype.card C.M₀ * Fintype.card C.M₁ : ℕ) : ℝ) *
        (Fintype.card C.L : ℝ) * ((Fintype.card C.R_E : ℝ) ^ 2) := by push_cast; ring
  rw [hcast, Real.logb_mul (mul_ne_zero hM_ne hL_ne) hR2_ne, Real.logb_mul hM_ne hL_ne,
    Real.logb_pow]
  rw [← Fintype.card_prod]
  push_cast
  linarith

/-- Joint Stinespring matrix for `cdqsToFRouting` from dilated local isometries `VA`, `VB` and
purified resource state `ψ` on `L × (R_E × P)`. -/
private def cdqsStinespring {Q L R_E P M₀ M₁ E_A E_B : Type*}
    [Fintype L] [Fintype R_E]
    (VA : Matrix (M₀ × E_A) (Q × L) ℂ) (VB : Matrix (M₁ × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × (R_E × P))) :
    Matrix ((M₀ × M₁) × (E_A × (E_B × P))) Q ℂ :=
  Matrix.of fun out q =>
    ∑ u : L × R_E, VA (out.1.1, out.2.1) (q, u.1) * VB (out.1.2, out.2.2.1) u.2 *
      ψ (u.1, (u.2, out.2.2.2))

private theorem cdqsStinespring_isometry {Q L R_E P M₀ M₁ E_A E_B : Type*}
    [DecidableEq Q] [Fintype L] [DecidableEq L] [Fintype R_E] [DecidableEq R_E]
    [Fintype P] [Fintype M₀] [Fintype M₁] [Fintype E_A] [Fintype E_B]
    (VA : Matrix (M₀ × E_A) (Q × L) ℂ) (VB : Matrix (M₁ × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × (R_E × P)))
    (hVA : VAᴴ * VA = 1) (hVB : VBᴴ * VB = 1) (hψ : ‖ψ‖ = 1) :
    (cdqsStinespring VA VB ψ)ᴴ * cdqsStinespring VA VB ψ = 1 := by
  let eOut : ((M₀ × M₁) × (E_A × (E_B × P))) ≃ (((M₀ × E_A) × (M₁ × E_B)) × P) :=
    { toFun := fun ⟨⟨m₀, m₁⟩, ⟨eA, ⟨eB, p⟩⟩⟩ => ⟨⟨⟨m₀, eA⟩, ⟨m₁, eB⟩⟩, p⟩
      invFun := fun ⟨⟨⟨m₀, eA⟩, ⟨m₁, eB⟩⟩, p⟩ => ⟨⟨m₀, m₁⟩, ⟨eA, ⟨eB, p⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl }
  ext q₁ q₂
  rw [Matrix.mul_apply]
  refine (eOut.symm.sum_comp fun j =>
    (cdqsStinespring VA VB ψ)ᴴ q₁ j * cdqsStinespring VA VB ψ j q₂).symm.trans ?_
  simp only [conjTranspose_apply, cdqsStinespring, of_apply, eOut, Equiv.coe_fn_symm_mk,
    Matrix.one_apply]
  have h1 : ∀ t : ((M₀ × E_A) × (M₁ × E_B)) × P,
      star (∑ u₁ : L × R_E, VA t.1.1 (q₁, u₁.1) * VB t.1.2 u₁.2 * ψ (u₁.1, (u₁.2, t.2))) *
        (∑ u₂ : L × R_E, VA t.1.1 (q₂, u₂.1) * VB t.1.2 u₂.2 * ψ (u₂.1, (u₂.2, t.2))) =
      ∑ u₁ : L × R_E, ∑ u₂ : L × R_E,
        (star (VA t.1.1 (q₁, u₁.1)) * VA t.1.1 (q₂, u₂.1)) *
        (star (VB t.1.2 u₁.2) * VB t.1.2 u₂.2) *
        (star (ψ (u₁.1, (u₁.2, t.2))) * ψ (u₂.1, (u₂.2, t.2))) := fun t => by
    simp only [star_sum, star_mul', Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u₁ : L × R_E,
      ∑ t : ((M₀ × E_A) × (M₁ × E_B)) × P, ∑ u₂ : L × R_E,
        (star (VA t.1.1 (q₁, u₁.1)) * VA t.1.1 (q₂, u₂.1)) *
        (star (VB t.1.2 u₁.2) * VB t.1.2 u₂.2) *
        (star (ψ (u₁.1, (u₁.2, t.2))) * ψ (u₂.1, (u₂.2, t.2))) =
      ∑ u₂ : L × R_E,
        ((VAᴴ * VA) (q₁, u₁.1) (q₂, u₂.1) * (VBᴴ * VB) u₁.2 u₂.2) *
          (∑ p : P, star (ψ (u₁.1, (u₁.2, p))) * ψ (u₂.1, (u₂.2, p))) := fun u₁ => by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u₂ _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_apply, conjTranspose_apply]
  simp_rw [h2, hVA, hVB, Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    have hcoll : ∀ u₁ : L × R_E,
        ∑ u₂ : L × R_E,
          ((if (q₁, u₁.1) = (q₁, u₂.1) then (1 : ℂ) else 0) * if u₁.2 = u₂.2 then 1 else 0) *
            (∑ p : P, star (ψ (u₁.1, (u₁.2, p))) * ψ (u₂.1, (u₂.2, p))) =
        ∑ p : P, ψ (u₁.1, (u₁.2, p)) * star (ψ (u₁.1, (u₁.2, p))) := fun u₁ => by
      rw [Finset.sum_eq_single u₁]
      · simp only [↓reduceIte, one_mul]
        refine sum_congr rfl fun p _ => mul_comm _ _
      · intro u₂ _ hu₂
        by_cases h1 : u₁.1 = u₂.1
        · have h2 : u₁.2 ≠ u₂.2 := fun h2 => hu₂ (Prod.ext h1 h2).symm
          simp [h2]
        · have h1' : (q₁, u₁.1) ≠ (q₁, u₂.1) := fun h => h1 (Prod.mk.inj h).2
          simp [h1']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hcoll]
    have hnorm : inner ℂ ψ ψ = 1 := by
      simp [hψ]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnorm
    simpa only [dotProduct, Pi.star_apply, Fintype.sum_prod_type] using hnorm
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
    have hne : (q₁, u₁.1) ≠ (q₂, u₂.1) := fun h => hq (Prod.mk.inj h).1
    simp [hne]

private theorem cdqsStinespring_partialTraceRight {Q L R_E P M₀ M₁ E_A E_B : Type*}
    [Fintype Q] [Fintype L] [Fintype R_E]
    [Fintype P] [Fintype E_A] [Fintype E_B]
    (VA : Matrix (M₀ × E_A) (Q × L) ℂ) (VB : Matrix (M₁ × E_B) R_E ℂ)
    (ψ : EuclideanSpace ℂ (L × (R_E × P))) (res : Matrix (L × R_E) (L × R_E) ℂ)
    (hpur : ∀ u₁ u₂ : L × R_E,
      ∑ p : P, ψ (u₁.1, (u₁.2, p)) * star (ψ (u₂.1, (u₂.2, p))) = res u₁ u₂)
    (ρ : Matrix Q Q ℂ) (m₀₁ m₀₂ : M₀) (m₁₁ m₁₂ : M₁) :
    Cslib.Quantum.partialTraceRight
        (cdqsStinespring VA VB ψ * ρ * (cdqsStinespring VA VB ψ)ᴴ)
        (m₀₁, m₁₁) (m₀₂, m₁₂) =
      ∑ u₁ : L × R_E, ∑ u₂ : L × R_E,
        res u₁ u₂ *
          ((∑ eA : E_A, ∑ q₁ : Q, ∑ q₂ : Q,
              VA (m₀₁, eA) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, eA) (q₂, u₂.1))) *
            (∑ eB : E_B, VB (m₁₁, eB) u₁.2 * star (VB (m₁₂, eB) u₂.2))) := by
  let eEnv : (E_A × (E_B × P)) ≃ ((E_A × E_B) × P) := (Equiv.prodAssoc E_A E_B P).symm
  rw [Cslib.Quantum.partialTraceRight_apply]
  refine (eEnv.symm.sum_comp fun k =>
    (cdqsStinespring VA VB ψ * ρ * (cdqsStinespring VA VB ψ)ᴴ)
      ((m₀₁, m₁₁), k) ((m₀₂, m₁₂), k)).symm.trans ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, cdqsStinespring, of_apply, eEnv,
    Equiv.symm_symm, Equiv.prodAssoc_apply]
  have h1 : ∀ t : (E_A × E_B) × P,
      ∑ q₂ : Q,
        (∑ q₁ : Q,
          (∑ u₁ : L × R_E, VA (m₀₁, t.1.1) (q₁, u₁.1) * VB (m₁₁, t.1.2) u₁.2 *
            ψ (u₁.1, (u₁.2, t.2))) * ρ q₁ q₂) *
        star (∑ u₂ : L × R_E, VA (m₀₂, t.1.1) (q₂, u₂.1) * VB (m₁₂, t.1.2) u₂.2 *
          ψ (u₂.1, (u₂.2, t.2))) =
      ∑ u₁ : L × R_E, ∑ u₂ : L × R_E,
        (ψ (u₁.1, (u₁.2, t.2)) * star (ψ (u₂.1, (u₂.2, t.2)))) *
          ((∑ q₁ : Q, ∑ q₂ : Q,
              VA (m₀₁, t.1.1) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, t.1.1) (q₂, u₂.1))) *
            (VB (m₁₁, t.1.2) u₁.2 * star (VB (m₁₂, t.1.2) u₂.2))) := fun t => by
    have hq : ∀ q₂ : Q,
        (∑ q₁ : Q,
          (∑ u₁ : L × R_E, VA (m₀₁, t.1.1) (q₁, u₁.1) * VB (m₁₁, t.1.2) u₁.2 *
            ψ (u₁.1, (u₁.2, t.2))) * ρ q₁ q₂) *
        star (∑ u₂ : L × R_E, VA (m₀₂, t.1.1) (q₂, u₂.1) * VB (m₁₂, t.1.2) u₂.2 *
          ψ (u₂.1, (u₂.2, t.2))) =
        ∑ u₁ : L × R_E, ∑ u₂ : L × R_E, ∑ q₁ : Q,
          (ψ (u₁.1, (u₁.2, t.2)) * star (ψ (u₂.1, (u₂.2, t.2)))) *
            (VA (m₀₁, t.1.1) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, t.1.1) (q₂, u₂.1)) *
              (VB (m₁₁, t.1.2) u₁.2 * star (VB (m₁₂, t.1.2) u₂.2))) := fun q₂ => by
      simp only [star_sum, star_mul', Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, u₁]; rw [Finset.sum_comm]
      refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => sum_congr rfl fun q₁ _ => by ring
    simp_rw [hq]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u₂ _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u₂ _ => ?_
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, pAB]
    dsimp only
    rw [← Finset.sum_mul]
  rw [← Finset.mul_sum, hpur u₁ u₂]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Theorem 14 (Part 2, `thm:CDQSandfRouting`)**: an `ε`-correct and `δ`-secure CDQS protocol `C`
yields a `(2√δ, ε)`-diamond-correct (hence `max ε (2√δ)`-diamond-correct) `f`-routing protocol
`cdqsToFRouting C`. -/
theorem cdqs_to_fRouting {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {C : CDQSProtocol X Y Q} {f : X × Y → Bool} {ε δ : ℝ}
    (hcorr : IsCDQSCorrect C f ε) (hsec : IsCDQSSecure C f δ) :
    IsFRoutingDiamondCorrect (cdqsToFRouting C) f (2 * Real.sqrt δ) ε := by
  have hJoint : ∀ (x : X) (y : Y),
      let E_A := Fin (Fintype.card C.M₀ * Fintype.card (Q × C.L))
      let E_B := Fin (Fintype.card C.M₁ * Fintype.card C.R_E)
      let M := E_A × (E_B × (C.L × C.R_E))
      ∃ (W : Matrix ((C.M₀ × C.M₁) × M) Q ℂ) (hW : Wᴴ * W = 1),
        (∀ ρ : Matrix Q Q ℂ,
          (channelOfBipartiteIsometry W hW).apply ρ = (C.channel x y).apply ρ) ∧
        (∀ ρ : Matrix Q Q ℂ,
          ((cdqsToFRouting C).firstRoundChannelBob x y).apply ρ = (C.channel x y).apply ρ) ∧
        (∀ ρ : Matrix Q Q ℂ,
          ((cdqsToFRouting C).firstRoundChannelAlice x y).apply ρ =
            ((ofEquiv (channelOfBipartiteIsometry_compEquiv W hW)).comp
              (channelOfBipartiteIsometry W hW).complementaryChannel).apply ρ) := by
    intro x y E_A E_B M
    let ΦA := (C.alice x).minimalKraus
    let ΦB := (C.bob y).minimalKraus
    let cA : Fin ΦA.numKraus ≃ E_A := finCongr (minimalKraus_numKraus (C.alice x))
    let cB : Fin ΦB.numKraus ≃ E_B := finCongr (minimalKraus_numKraus (C.bob y))
    let VA : Matrix (C.M₀ × E_A) (Q × C.L) ℂ :=
      Matrix.of fun p ql => ΦA.stinespringIsometry (p.1, cA.symm p.2) ql
    let VB : Matrix (C.M₁ × E_B) C.R_E ℂ :=
      Matrix.of fun p r => ΦB.stinespringIsometry (p.1, cB.symm p.2) r
    have hVA : VAᴴ * VA = 1 := by
      ext a b
      have h := congrFun (congrFun ΦA.stinespringIsometry_conjTranspose_mul a) b
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h ⊢
      rw [← h]
      refine sum_congr rfl fun m₀ _ => ?_
      rw [← cA.sum_comp]
      refine sum_congr rfl fun k _ => by simp [VA, conjTranspose_apply]
    have hVB : VBᴴ * VB = 1 := by
      ext a b
      have h := congrFun (congrFun ΦB.stinespringIsometry_conjTranspose_mul a) b
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h ⊢
      rw [← h]
      refine sum_congr rfl fun m₁ _ => ?_
      rw [← cB.sum_comp]
      refine sum_congr rfl fun k _ => by simp [VB, conjTranspose_apply]
    let W : Matrix ((C.M₀ × C.M₁) × M) Q ℂ :=
      cdqsStinespring VA VB (purifyBipartite C.resource)
    have hW : Wᴴ * W = 1 :=
      cdqsStinespring_isometry VA VB (purifyBipartite C.resource) hVA hVB
        (purifyBipartite_norm C.resource_dm)
    -- Show `firstRoundChannel x y` equals `reindex prodComm prodComm (W * ρ * Wᴴ)`!
    have hFR_W : ∀ ρ : Matrix Q Q ℂ,
        ((cdqsToFRouting C).firstRoundChannel x y).apply ρ =
          reindex (Equiv.prodComm (C.M₀ × C.M₁) M) (Equiv.prodComm (C.M₀ × C.M₁) M)
            (W * ρ * Wᴴ) := by
      intro ρ
      rw [NLQCProtocol.apply_firstRoundChannel, NLQCProtocol.apply_appendResourceChan]
      obtain ⟨s, HL, HR, _, _, hdecomp⟩ :=
        exists_hermitian_tensor_decomp (purifyBipartite C.resource)
      let ΦA_ch : QuantumChannel (Q × C.L) (E_A × C.M₀) := (cdqsToFRouting C).alice x
      let ΦB_ch : QuantumChannel (C.R_E × (C.L × C.R_E)) ((E_B × (C.L × C.R_E)) × C.M₁) :=
        (cdqsToFRouting C).bob y
      let T : QuantumChannel ((Q × C.L) × (C.R_E × (C.L × C.R_E)))
          ((E_A × C.M₀) × ((E_B × (C.L × C.R_E)) × C.M₁)) :=
        ΦA_ch.tensor ΦB_ch
      let eReg : ((E_A × C.M₀) × ((E_B × (C.L × C.R_E)) × C.M₁)) ≃ (M × (C.M₀ × C.M₁)) :=
        { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      change reindex eReg eReg
          (T.apply
            (reindex (Equiv.prodAssoc Q C.L (C.R_E × (C.L × C.R_E))).symm
              (Equiv.prodAssoc Q C.L (C.R_E × (C.L × C.R_E))).symm
              (ρ ⊗ₖ pureState (purifyBipartite C.resource)))) =
        reindex (Equiv.prodComm (C.M₀ × C.M₁) M) (Equiv.prodComm (C.M₀ × C.M₁) M) (W * ρ * Wᴴ)
      rw [hdecomp, reindex_kronecker_hermitian_sum, map_sum]
      ext ⟨⟨eA₁, ⟨eB₁, p₁⟩⟩, ⟨m₀₁, m₁₁⟩⟩ ⟨⟨eA₂, ⟨eB₂, p₂⟩⟩, ⟨m₀₂, m₁₂⟩⟩
      simp only [reindex_apply, submatrix_apply, Matrix.sum_apply, eReg, Equiv.coe_fn_symm_mk,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hA_ent : ∀ (α : _),
          (ΦA_ch.apply (ρ ⊗ₖ HL α)) (eA₁, m₀₁) (eA₂, m₀₂) =
          (VA * (ρ ⊗ₖ HL α) * VAᴴ) (m₀₁, eA₁) (m₀₂, eA₂) := fun α => by
        let eA : (C.M₀ × Fin ΦA.numKraus) ≃ (E_A × C.M₀) :=
          (Equiv.prodComm C.M₀ (Fin ΦA.numKraus)).trans (cA.prodCongr (Equiv.refl C.M₀))
        change ((ofEquiv eA).comp
          (ofIsometry ΦA.stinespringIsometry ΦA.stinespringIsometry_conjTranspose_mul)).apply
            (ρ ⊗ₖ HL α) (eA₁, m₀₁) (eA₂, m₀₂) = _
        rw [apply_comp, apply_ofEquiv, apply_ofIsometry]
        simp only [reindex_apply, submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
          VA, of_apply, eA, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
          Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Equiv.prodComm_symm,
          Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hB_ent : ∀ (α : _),
          (ΦB_ch.apply (HR α)) ((eB₁, p₁), m₁₁) ((eB₂, p₂), m₁₂) =
          ∑ r₁ : C.R_E, ∑ r₂ : C.R_E,
            VB (m₁₁, eB₁) r₁ * HR α (r₁, p₁) (r₂, p₂) * star (VB (m₁₂, eB₂) r₂) := fun α => by
        let eB : ((C.M₁ × Fin ΦB.numKraus) × (C.L × C.R_E)) ≃ ((E_B × (C.L × C.R_E)) × C.M₁) :=
          { toFun := fun ⟨⟨m₁, e⟩, p⟩ => ⟨⟨cB e, p⟩, m₁⟩
            invFun := fun ⟨⟨e, p⟩, m₁⟩ => ⟨⟨m₁, cB.symm e⟩, p⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
            right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
        change ((ofEquiv eB).comp
          ((ofIsometry ΦB.stinespringIsometry ΦB.stinespringIsometry_conjTranspose_mul).tensor
            (QuantumChannel.id (C.L × C.R_E)))).apply
              (HR α) ((eB₁, p₁), m₁₁) ((eB₂, p₂), m₁₂) = _
        rw [apply_comp, apply_ofEquiv]
        simp only [reindex_apply, submatrix_apply, eB, Equiv.coe_fn_symm_mk]
        have hHR : HR α = ∑ r₁ : C.R_E, ∑ r₂ : C.R_E,
            single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun a b => HR α (r₁, a) (r₂, b) := by
          ext ⟨r₁, a⟩ ⟨r₂, b⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
          rw [Finset.sum_eq_single r₁]
          · rw [Finset.sum_eq_single r₂]
            · simp
            · intro y' _ hy'; simp [hy']
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x' _ hx'; simp [hx']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        conv_lhs => rw [hHR]
        rw [map_sum, Matrix.sum_apply]
        refine sum_congr rfl fun r₁ _ => ?_
        rw [map_sum, Matrix.sum_apply]
        refine sum_congr rfl fun r₂ _ => ?_
        rw [apply_tensor_kronecker, apply_ofIsometry, apply_id, kroneckerMap_apply, of_apply]
        simp only [Matrix.mul_apply, conjTranspose_apply, single_apply]
        rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single r₁]
          · simp only [↓reduceIte, and_self, mul_one, VB, of_apply]; ring
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r' _ hr'
          rw [Finset.sum_eq_zero, zero_mul]
          intro r'' _
          simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hps : ∀ u₁ u₂ : C.L × C.R_E,
          purifyBipartite C.resource (u₁.1, (u₁.2, p₁)) *
            star (purifyBipartite C.resource (u₂.1, (u₂.2, p₂))) =
          ∑ α, (s α : ℂ) * (HL α u₁.1 u₂.1 * HR α (u₁.2, p₁) (u₂.2, p₂)) := fun u₁ u₂ => by
        have h := congrFun (congrFun hdecomp (u₁.1, (u₁.2, p₁))) (u₂.1, (u₂.2, p₂))
        simpa only [pureState_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          kroneckerMap_apply] using h
      simp_rw [map_smul, T, apply_tensor_kronecker, Matrix.smul_apply, smul_eq_mul,
        kroneckerMap_apply, hA_ent, hB_ent]
      -- Show RHS `(W * ρ * Wᴴ)` equals the LHS sum over `α`.
      have hRHS_eq :
          (W * ρ * Wᴴ) ((m₀₁, m₁₁), (eA₁, (eB₁, p₁))) ((m₀₂, m₁₂), (eA₂, (eB₂, p₂))) =
          ∑ α, (s α : ℂ) *
            ((VA * (ρ ⊗ₖ HL α) * VAᴴ) (m₀₁, eA₁) (m₀₂, eA₂) *
              ∑ r₁ : C.R_E, ∑ r₂ : C.R_E,
                VB (m₁₁, eB₁) r₁ * HR α (r₁, p₁) (r₂, p₂) * star (VB (m₁₂, eB₂) r₂)) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, W, cdqsStinespring, of_apply,
          kroneckerMap_apply]
        have h1 :
            ∑ q₂ : Q,
              (∑ q₁ : Q,
                (∑ u₁ : C.L × C.R_E, VA (m₀₁, eA₁) (q₁, u₁.1) * VB (m₁₁, eB₁) u₁.2 *
                  purifyBipartite C.resource (u₁.1, (u₁.2, p₁))) * ρ q₁ q₂) *
              star (∑ u₂ : C.L × C.R_E, VA (m₀₂, eA₂) (q₂, u₂.1) * VB (m₁₂, eB₂) u₂.2 *
                purifyBipartite C.resource (u₂.1, (u₂.2, p₂))) =
            ∑ u₁ : C.L × C.R_E, ∑ u₂ : C.L × C.R_E,
              (purifyBipartite C.resource (u₁.1, (u₁.2, p₁)) *
                star (purifyBipartite C.resource (u₂.1, (u₂.2, p₂)))) *
                ((∑ q₂ : Q, ∑ q₁ : Q,
                    VA (m₀₁, eA₁) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, eA₂) (q₂, u₂.1))) *
                  (VB (m₁₁, eB₁) u₁.2 * star (VB (m₁₂, eB₂) u₂.2))) := by
          have hq : ∀ q₂ : Q,
              (∑ q₁ : Q,
                (∑ u₁ : C.L × C.R_E, VA (m₀₁, eA₁) (q₁, u₁.1) * VB (m₁₁, eB₁) u₁.2 *
                  purifyBipartite C.resource (u₁.1, (u₁.2, p₁))) * ρ q₁ q₂) *
              star (∑ u₂ : C.L × C.R_E, VA (m₀₂, eA₂) (q₂, u₂.1) * VB (m₁₂, eB₂) u₂.2 *
                purifyBipartite C.resource (u₂.1, (u₂.2, p₂))) =
              ∑ u₁ : C.L × C.R_E, ∑ u₂ : C.L × C.R_E, ∑ q₁ : Q,
                (purifyBipartite C.resource (u₁.1, (u₁.2, p₁)) *
                  star (purifyBipartite C.resource (u₂.1, (u₂.2, p₂)))) *
                  (VA (m₀₁, eA₁) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, eA₂) (q₂, u₂.1)) *
                    (VB (m₁₁, eB₁) u₁.2 * star (VB (m₁₂, eB₂) u₂.2))) := fun q₂ => by
            simp only [star_sum, star_mul', Finset.sum_mul]
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => enter [2, u₁]; rw [Finset.sum_comm]
            refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ =>
              sum_congr rfl fun q₁ _ => by ring
          simp_rw [hq]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun u₂ _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
        rw [h1]
        conv_lhs =>
          simp only [hps]
          enter [2, u₁, 2, u₂]
          rw [Finset.sum_mul]
        have hswap : ∀ u₁ : C.L × C.R_E,
            ∑ u₂ : C.L × C.R_E, ∑ α,
              (s α : ℂ) * (HL α u₁.1 u₂.1 * HR α (u₁.2, p₁) (u₂.2, p₂)) *
                ((∑ q₂ : Q, ∑ q₁ : Q,
                    VA (m₀₁, eA₁) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, eA₂) (q₂, u₂.1))) *
                  (VB (m₁₁, eB₁) u₁.2 * star (VB (m₁₂, eB₂) u₂.2))) =
            ∑ α, ∑ u₂ : C.L × C.R_E,
              (s α : ℂ) * (HL α u₁.1 u₂.1 * HR α (u₁.2, p₁) (u₂.2, p₂)) *
                ((∑ q₂ : Q, ∑ q₁ : Q,
                    VA (m₀₁, eA₁) (q₁, u₁.1) * ρ q₁ q₂ * star (VA (m₀₂, eA₂) (q₂, u₂.1))) *
                  (VB (m₁₁, eB₁) u₁.2 * star (VB (m₁₂, eB₂) u₂.2))) := fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun α _ => ?_
        rw [Fintype.sum_prod_type]
        conv_lhs => enter [2, l₁, 2, r₁]; rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
        -- Swap `r₁` past `l₂` on LHS, and align with RHS (`q₂, l₂, q₁, l₁, r₁, r₂`).
        have hL' : ∀ l₁ : C.L,
            ∑ r₁ : C.R_E, ∑ l₂ : C.L, ∑ r₂ : C.R_E, ∑ q₂ : Q, ∑ q₁ : Q,
              (s α : ℂ) * (HL α l₁ l₂ * HR α (r₁, p₁) (r₂, p₂)) *
                (VA (m₀₁, eA₁) (q₁, l₁) * ρ q₁ q₂ * star (VA (m₀₂, eA₂) (q₂, l₂)) *
                  (VB (m₁₁, eB₁) r₁ * star (VB (m₁₂, eB₂) r₂))) =
            ∑ l₂ : C.L, ∑ q₂ : Q, ∑ q₁ : Q, ∑ r₁ : C.R_E, ∑ r₂ : C.R_E,
              (s α : ℂ) *
                (VA (m₀₁, eA₁) (q₁, l₁) * (ρ q₁ q₂ * HL α l₁ l₂) *
                  star (VA (m₀₂, eA₂) (q₂, l₂)) *
                  (VB (m₁₁, eB₁) r₁ * HR α (r₁, p₁) (r₂, p₂) * star (VB (m₁₂, eB₂) r₂))) :=
          fun l₁ => by
            rw [Finset.sum_comm]
            refine sum_congr rfl fun l₂ _ => ?_
            conv_lhs => enter [2, r₁]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun q₂ _ => ?_
            conv_lhs => enter [2, r₁]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine sum_congr rfl fun q₁ _ => sum_congr rfl fun r₁ _ =>
              sum_congr rfl fun r₂ _ => by ring
        simp_rw [hL']
        rw [Finset.sum_comm]
        conv_lhs => enter [2, l₂]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun q₂ _ => sum_congr rfl fun l₂ _ => ?_
        rw [Finset.sum_comm]
      exact hRHS_eq.symm
    -- Show `channelOfBipartiteIsometry W hW = C.channel x y`!
    have hChan_eq : ∀ ρ : Matrix Q Q ℂ,
        (channelOfBipartiteIsometry W hW).apply ρ = (C.channel x y).apply ρ := by
      intro ρ
      rw [apply_channelOfBipartiteIsometry, CDQSProtocol.apply_channel,
        CDQSProtocol.apply_appendResourceChan]
      have hres : C.resource = ∑ u₁ : C.L × C.R_E, ∑ u₂ : C.L × C.R_E,
          C.resource u₁ u₂ • (single u₁.1 u₂.1 (1 : ℂ) ⊗ₖ single u₁.2 u₂.2 (1 : ℂ)) := by
        ext ⟨l₁, r₁⟩ ⟨l₂, r₂⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
          single_apply]
        rw [Finset.sum_eq_single (l₁, r₁)]
        · rw [Finset.sum_eq_single (l₂, r₂)]
          · simp
          · intro u₂ _ hu₂
            by_cases h1 : u₂.1 = l₂
            · have h2 : u₂.2 ≠ r₂ := fun h2 => hu₂ (Prod.ext h1 h2)
              simp [h2]
            · simp [h1]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro u₁ _ hu₁
          refine Finset.sum_eq_zero fun u₂ _ => ?_
          by_cases h1 : u₁.1 = l₁
          · have h2 : u₁.2 ≠ r₁ := fun h2 => hu₁ (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hre : reindex (Equiv.prodAssoc Q C.L C.R_E).symm (Equiv.prodAssoc Q C.L C.R_E).symm
          (ρ ⊗ₖ C.resource) =
          ∑ u₁ : C.L × C.R_E, ∑ u₂ : C.L × C.R_E,
            C.resource u₁ u₂ •
              ((ρ ⊗ₖ single u₁.1 u₂.1 (1 : ℂ)) ⊗ₖ single u₁.2 u₂.2 (1 : ℂ)) := by
        conv_lhs => rw [hres]
        ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
        simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
          kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => by ring
      rw [hre]
      simp_rw [map_sum, map_smul, apply_tensor_kronecker]
      ext ⟨m₀₁, m₁₁⟩ ⟨m₀₂, m₁₂⟩
      rw [cdqsStinespring_partialTraceRight VA VB (purifyBipartite C.resource) C.resource
        (fun u₁ u₂ => purifyBipartite_mul_star_sum C.resource_dm u₁.1 u₂.1 u₁.2 u₂.2)
        ρ m₀₁ m₀₂ m₁₁ m₁₂]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      have hA_min : ∀ l₁ l₂ : C.L,
          ((C.alice x).apply (ρ ⊗ₖ single l₁ l₂ (1 : ℂ))) m₀₁ m₀₂ =
          ∑ eA : E_A, ∑ q₁ : Q, ∑ q₂ : Q,
            VA (m₀₁, eA) (q₁, l₁) * ρ q₁ q₂ * star (VA (m₀₂, eA) (q₂, l₂)) := by
        intro l₁ l₂
        rw [← apply_minimalKraus (C.alice x), ← partialTraceRight_stinespring ΦA,
          Cslib.Quantum.partialTraceRight_apply, ← cA.sum_comp]
        refine sum_congr rfl fun eA _ => ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, single_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single l₂]
        · conv_rhs => rw [Finset.sum_comm]
          refine sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single l₁]
          · rw [Finset.sum_mul]
            refine sum_congr rfl fun q₁ _ => by
              simp only [↓reduceIte, and_self, mul_one, VA, of_apply, Equiv.symm_apply_apply]
          · intro l' _ hl'; refine Finset.sum_eq_zero fun q₁ _ => by simp [Ne.symm hl']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun q₂ _ => ?_
          rw [Finset.sum_eq_zero, zero_mul]
          intro q₁ _
          exact Finset.sum_eq_zero fun l'' _ => by simp [Ne.symm hl']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hB_min : ∀ r₁ r₂ : C.R_E,
          ((C.bob y).apply (single r₁ r₂ (1 : ℂ))) m₁₁ m₁₂ =
          ∑ eB : E_B, VB (m₁₁, eB) r₁ * star (VB (m₁₂, eB) r₂) := by
        intro r₁ r₂
        rw [← apply_minimalKraus (C.bob y), ← partialTraceRight_stinespring ΦB,
          Cslib.Quantum.partialTraceRight_apply, ← cB.sum_comp]
        refine sum_congr rfl fun eB _ => ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, single_apply]
        rw [Finset.sum_eq_single r₂]
        · rw [Finset.sum_eq_single r₁]
          · simp only [↓reduceIte, and_self, mul_one, VB, of_apply, Equiv.symm_apply_apply]
          · intro r' _ hr'; simp [Ne.symm hr']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r' _ hr'
          rw [Finset.sum_eq_zero, zero_mul]
          intro r'' _
          simp [Ne.symm hr']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => ?_
      rw [hA_min u₁.1 u₂.1, hB_min u₁.2 u₂.2]
    refine ⟨W, hW, hChan_eq, fun ρ => ?_, fun ρ => ?_⟩
    · -- `firstRoundChannelBob = partialTraceRight (W ρ Wᴴ) = C.channel x y`
      rw [NLQCProtocol.apply_firstRoundChannelBob, hFR_W, ← hChan_eq,
        apply_channelOfBipartiteIsometry]
      let X : Matrix ((C.M₀ × C.M₁) × M) ((C.M₀ × C.M₁) × M) ℂ := W * ρ * Wᴴ
      change Cslib.Quantum.partialTraceLeft
          (reindex (Equiv.prodComm (C.M₀ × C.M₁) M) (Equiv.prodComm (C.M₀ × C.M₁) M) X) =
        Cslib.Quantum.partialTraceRight X
      ext a b
      simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        reindex_apply, submatrix_apply]
    · -- `firstRoundChannelAlice = partialTraceLeft (W ρ Wᴴ)`
      rw [NLQCProtocol.apply_firstRoundChannelAlice, hFR_W,
        apply_complementaryChannel_channelOfBipartiteIsometry W hW]
      let X : Matrix ((C.M₀ × C.M₁) × M) ((C.M₀ × C.M₁) × M) ℂ := W * ρ * Wᴴ
      change Cslib.Quantum.partialTraceRight
          (reindex (Equiv.prodComm (C.M₀ × C.M₁) M) (Equiv.prodComm (C.M₀ × C.M₁) M) X) =
        Cslib.Quantum.partialTraceLeft X
      ext a b
      simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        reindex_apply, submatrix_apply]
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · -- Alice's `2√δ`-recovery when `f (x, y) = false`, via KSW recovery-from-privacy!
    obtain ⟨σ, hσ_dm, hσ_close⟩ := hsec x y hxy
    obtain ⟨W, hW, hChan, _, hAlice⟩ := hJoint x y
    let ΦB' := channelOfBipartiteIsometry W hW
    have hpriv : diamondNormDiff ΦB' (constChan Q σ hσ_dm) ≤ δ := by
      have hEq : ∀ ρ, ΦB'.apply ρ = (C.channel x y).apply ρ := hChan
      rw [diamondNormDiff_congr_left hEq, diamondNormDiff_comm]
      exact hσ_close
    obtain ⟨D_env, hD_env⟩ := exists_decoder_complementary_close ΦB' σ hσ_dm hpriv
    let eM := channelOfBipartiteIsometry_compEquiv W hW
    let D_A := D_env.comp (ofEquiv eM.symm)
    refine ⟨D_A, ?_⟩
    let Φ_A : QuantumChannel Q (Fin (Fintype.card C.M₀ * Fintype.card (Q × C.L)) ×
        (Fin (Fintype.card C.M₁ * Fintype.card C.R_E) × (C.L × C.R_E))) :=
      (cdqsToFRouting C).firstRoundChannelAlice x y
    change (D_A.comp Φ_A).diamondNormDiff (QuantumChannel.id Q) ≤ 2 * Real.sqrt δ
    have hEq : ∀ ρ : Matrix Q Q ℂ,
        (D_A.comp Φ_A).apply ρ = (D_env.comp ΦB'.complementaryChannel).apply ρ := fun ρ => by
      rw [apply_comp]
      refine (congrArg D_A.apply (hAlice ρ)).trans ?_
      dsimp only [D_A]
      rw [apply_comp, apply_comp, apply_ofEquiv, apply_ofEquiv, apply_comp]
      congr 1
      ext i j
      simp [reindex_apply, submatrix_apply, eM, ΦB']
    rwa [diamondNormDiff_congr_left hEq]
  · -- Bob's `ε`-recovery when `f (x, y) = true`!
    obtain ⟨D_B, hD_B⟩ := hcorr x y hxy
    obtain ⟨W, hW, _, hBob, _⟩ := hJoint x y
    refine ⟨D_B, ?_⟩
    let Φ_bob : QuantumChannel Q (C.M₀ × C.M₁) := (cdqsToFRouting C).firstRoundChannelBob x y
    change (D_B.comp Φ_bob).diamondNormDiff (QuantumChannel.id Q) ≤ ε
    have hEq : ∀ ρ, (D_B.comp Φ_bob).apply ρ = (D_B.comp (C.channel x y)).apply ρ := fun ρ => by
      rw [apply_comp, apply_comp]
      exact congrArg D_B.apply (hBob ρ)
    rwa [diamondNormDiff_congr_left hEq]

/-- **Theorem 14 (`thm:CDQSandfRouting`)**: combined two-way equivalence between `f`-routing and
CDQS with matching resource and message complexity bounds. -/
theorem thm_cdqs_and_fRouting {X Y Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (f : X × Y → Bool) :
    (∀ (P : NLQCProtocol X Y Q) {ε : ℝ},
      IsFRoutingDiamondCorrect P f ε ε →
      IsCDQSCorrect (fRoutingToCDQS P) f ε ∧
        IsCDQSSecure (fRoutingToCDQS P) f (2 * Real.sqrt ε)) ∧
    (∀ (C : CDQSProtocol X Y Q) {ε δ : ℝ},
      IsCDQSCorrect C f ε → IsCDQSSecure C f δ →
      IsFRoutingDiamondCorrect (cdqsToFRouting C) f (max ε (2 * Real.sqrt δ))
          (max ε (2 * Real.sqrt δ)) ∧
        (cdqsToFRouting C).entanglementCost ≤ Real.logb 2 (Fintype.card C.L : ℝ)) := by
  refine ⟨fun P _ hP => fRouting_to_cdqs hP, fun C ε δ hcorr hsec => ?_⟩
  have hFR := cdqs_to_fRouting hcorr hsec
  refine ⟨⟨fun x y hxy => ?_, fun x y hxy => ?_⟩, cdqsToFRouting_entanglementCost_le C⟩
  · obtain ⟨D, hD⟩ := hFR.1 x y hxy
    exact ⟨D, le_trans hD (le_max_right ε (2 * Real.sqrt δ))⟩
  · obtain ⟨D, hD⟩ := hFR.2 x y hxy
    exact ⟨D, le_trans hD (le_max_left ε (2 * Real.sqrt δ))⟩

end Theorem14Part2

/-! ### Section 3.3 CDS Randomness Lower Bounds (`main.tex` Eqs. L856–863) -/

section CDSLowerBounds

private def boolEquivFin1Bool : Bool ≃ (Fin 1 → Bool) where
  toFun b _ := b
  invFun g := g 0
  left_inv _ := rfl
  right_inv g := funext fun i => by fin_cases i; rfl

/-- Converting an `(ε, δ)`-CDS protocol hiding 2 bits into a `(√δ, ε)`-fidelity qubit `f`-routing
protocol with entanglement cost `≤ C.randomnessCost`. -/
private theorem exists_fRouting_of_cds {X Y : Type*}
    {C : CDSProtocol X Y ((Fin 1 → Bool) × (Fin 1 → Bool))} {f : X × Y → Bool} {ε δ : ℝ}
    (hcorr : IsCDSCorrect C f ε) (hsec : IsCDSSecure C f δ) :
    ∃ P : NLQCProtocol X Y Bool,
      IsFRoutingCorrect P f (Real.sqrt δ) ε ∧ P.entanglementCost ≤ C.randomnessCost := by
  have hcdqs_corr := cds_to_cdqs_correct_sharp hcorr
  have hcdqs_sec := cds_to_cdqs_secure hsec
  let P₁ := cdqsToFRouting (cdsToCDQS C)
  have hP₁_diam : IsFRoutingDiamondCorrect P₁ f (2 * Real.sqrt δ) (2 * ε) :=
    cdqs_to_fRouting hcdqs_corr hcdqs_sec
  let P := P₁.congrQ boolEquivFin1Bool
  have hP_diam : IsFRoutingDiamondCorrect P f (2 * Real.sqrt δ) (2 * ε) :=
    isFRoutingDiamondCorrect_congrQ boolEquivFin1Bool hP₁_diam
  have hP_fid : IsFRoutingCorrect P f (Real.sqrt δ) ε := by
    have h := isFRoutingCorrect_half_of_diamond hP_diam
    have h1 : (2 * Real.sqrt δ) / 2 = Real.sqrt δ := by ring
    have h2 : (2 * ε) / 2 = ε := by ring
    rwa [h1, h2] at h
  have hcost : P.entanglementCost ≤ C.randomnessCost := by
    rw [NLQCProtocol.entanglementCost_congrQ]
    exact cdqsToFRouting_entanglementCost_le (cdsToCDQS C)
  exact ⟨P, hP_fid, hcost⟩

/-- **Equation L856 (`ppCDS̄(f) ≥ FR₀(f)`)**: for any `0 ≤ ε ≤ 1/20`, perfectly private CDS
randomness complexity lower-bounds `fRoutingCostZero f`. -/
theorem ppCDSRandomness_ge_fRoutingCostZero {X Y : Type} [Finite X]
    (f : X × Y → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20) :
    fRoutingCostZero f ≤ ppCDSRandomness f ε := by
  obtain ⟨C₀, hC₀_corr, hC₀_sec⟩ := exists_cds_zero_zero 1 f
  have hC₀_corr' : IsCDSCorrect C₀ f ε := by
    obtain ⟨D, hD⟩ := hC₀_corr
    exact ⟨D, fun s x y hxy => le_trans (by linarith) (hD s x y hxy)⟩
  refine le_csInf ⟨C₀.randomnessCost, C₀, hC₀_corr', hC₀_sec, rfl⟩ ?_
  rintro c ⟨C, hcorr, hsec, rfl⟩
  obtain ⟨P, hP_fid, hcost⟩ := exists_fRouting_of_cds hcorr hsec
  rw [Real.sqrt_zero] at hP_fid
  have hP_fid' : IsFRoutingCorrect P f 0 (1 / 20) :=
    ⟨hP_fid.1, fun x y hxy => let ⟨D, hD⟩ := hP_fid.2 x y hxy; ⟨D, by linarith⟩⟩
  exact le_trans (fRoutingCost_le hP_fid') hcost

/-- **Equation L857 (`pcCDS̄(f) ≥ FR₁(f)`)**: for any `0 ≤ δ ≤ 1/400` (so `√δ ≤ 1/20`),
perfectly correct CDS randomness complexity lower-bounds `fRoutingCostOne f`. -/
theorem pcCDSRandomness_ge_fRoutingCostOne {X Y : Type} [Finite X]
    (f : X × Y → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 400) :
    fRoutingCostOne f ≤ pcCDSRandomness f δ := by
  obtain ⟨C₀, hC₀_corr, hC₀_sec⟩ := exists_cds_zero_zero 1 f
  have hC₀_sec' : IsCDSSecure C₀ f δ := by
    intro x y hxy
    obtain ⟨Sim, hSim⟩ := hC₀_sec x y hxy
    exact ⟨Sim, fun s => le_trans (hSim s) hδ0⟩
  refine le_csInf ⟨C₀.randomnessCost, C₀, hC₀_corr, hC₀_sec', rfl⟩ ?_
  rintro c ⟨C, hcorr, hsec, rfl⟩
  obtain ⟨P, hP_fid, hcost⟩ := exists_fRouting_of_cds hcorr hsec
  have hsqrt : Real.sqrt δ ≤ 1 / 20 := by
    rw [show (1 / 20 : ℝ) = Real.sqrt (1 / 400) by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hδ
  have hP_fid' : IsFRoutingCorrect P f (1 / 20) 0 :=
    ⟨fun x y hxy => let ⟨D, hD⟩ := hP_fid.1 x y hxy; ⟨D, by linarith⟩, hP_fid.2⟩
  exact le_trans (fRoutingCost_le hP_fid') hcost

/-- **Equation L862 (`ppCDS̄(f) ≥ (1/4) log₂ rank g|_f`)**: holds for every `0 ≤ ε < 1/2`. -/
theorem ppCDSRandomness_ge_quarter_log_rank {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hrpos : 0 < minZeroPatternRank f) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank f : ℝ) ≤ ppCDSRandomness f ε := by
  obtain ⟨C₀, hC₀_corr, hC₀_sec⟩ := exists_cds_zero_zero 1 f
  have hC₀_corr' : IsCDSCorrect C₀ f ε := by
    obtain ⟨D, hD⟩ := hC₀_corr
    exact ⟨D, fun s x y hxy => le_trans (by linarith) (hD s x y hxy)⟩
  refine le_csInf ⟨C₀.randomnessCost, C₀, hC₀_corr', hC₀_sec, rfl⟩ ?_
  rintro c ⟨C, hcorr, hsec, rfl⟩
  obtain ⟨P, hP_fid, hcost⟩ := exists_fRouting_of_cds hcorr hsec
  rw [Real.sqrt_zero] at hP_fid
  have hε' : ε < 1 - (Fintype.card Bool : ℝ)⁻¹ := by norm_num; linarith
  exact le_trans (entanglementCost_ge_quarter_log_rank_zero hε' hP_fid hrpos) hcost

/-- **Equation L863 (`pcCDS̄(f) ≥ (1/4) log₂ rank g|_{¬f}`)**: holds for every `0 ≤ δ < 1/4`. -/
theorem pcCDSRandomness_ge_quarter_log_rank {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 4)
    (hrpos : 0 < minZeroPatternRank (fun p => !(f p))) :
    (1 / 4 : ℝ) * Real.logb 2 (minZeroPatternRank (fun p => !(f p)) : ℝ) ≤
      pcCDSRandomness f δ := by
  obtain ⟨C₀, hC₀_corr, hC₀_sec⟩ := exists_cds_zero_zero 1 f
  have hC₀_sec' : IsCDSSecure C₀ f δ := by
    intro x y hxy
    obtain ⟨Sim, hSim⟩ := hC₀_sec x y hxy
    exact ⟨Sim, fun s => le_trans (hSim s) hδ0⟩
  refine le_csInf ⟨C₀.randomnessCost, C₀, hC₀_corr, hC₀_sec', rfl⟩ ?_
  rintro c ⟨C, hcorr, hsec, rfl⟩
  obtain ⟨P, hP_fid, hcost⟩ := exists_fRouting_of_cds hcorr hsec
  have hsqrt : Real.sqrt δ < 1 - (Fintype.card Bool : ℝ)⁻¹ := by
    have h1 : (1 - (Fintype.card Bool : ℝ)⁻¹) = Real.sqrt (1 / 4) := by
      have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h1]
    exact Real.sqrt_lt_sqrt hδ0 hδ
  exact le_trans (entanglementCost_ge_quarter_log_rank_one hsqrt hP_fid hrpos) hcost

end CDSLowerBounds

end Papers.arxiv_2402_18647
