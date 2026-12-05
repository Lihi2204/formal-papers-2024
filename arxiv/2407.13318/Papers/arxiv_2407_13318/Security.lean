module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Kumar, Kunal Dey, Vikas Srivastava,
   Sumit Kumar Debnath, Ashok Kumar Das, Shehzad Ashraf Chaudhry, "Isogeny-based Post-Quantum
   Proxy Signature for Internet of Things", arXiv:2407.13318, https://arxiv.org/abs/2407.13318.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13318.CSIPS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Hybrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Security Analysis and Formal Refutations of CSI-PS (`arXiv:2407.13318`)

This module formalizes both the sound intermediate lemmas and the formal refutations of
Section "Security" of `arXiv:2407.13318` (`main.tex:605-636`):

## Sound intermediate results
- `hybrid_game_triangle_ineq` and `hybrid_game_negligible_bound`: the three-hop hybrid game
  triangle inequality and sum-of-negligibles closure (`main.tex:619-623`).
- `extract_gaip_of_contrasting_transcripts`: special-soundness GAIP extraction when two valid
  transcripts share commitments `Y` and satisfy `D₁ (i, j) = 0`, `D₂ (i, j) ≠ 0` (`main.tex:625`).
- `same_nonzero_branch_uninformative` and `zero_index_branch_uninformative`: exact algebraic
  characterizations showing why two distinct non-zero challenges `D₁ (i, j) ≠ 0, D₂ (i, j) ≠ 0`
  or index `h' i = 0` leak no secret-key information.

## Formal refutations (proved unconditionally under standard Lean axioms)
Because `ProxyShareVer` (`main.tex:461-464`) and `ProxySigVer` (`main.tex:547-550`) collapse all
`L₁` non-zero challenge values in `Fin (L₁ + 1)` into a single branch `[y] E₀` / `[η] E₀` that
never depends on `PK_A` or `PK_B`, a zero-signing-query, 1-hash-query adversary (`zeroKeyForger`)
forges valid proxy signatures and proxy shares for *any* CSIDH group action (regardless of GAIP
hardness):
- `csips_rom_uf_cma_one_query_forgery_prob`: in the canonical `ROMSignature.eufCmaGame`,
  `zeroKeyForger` succeeds with probability at least `(L₁ / (L₁ + 1)) ^ (M₁ * M₂)` (exceeding
  `93%` for the flagship IoT parameters).
- `csips_rom_uf_cma_active_h_forgery_prob` & `csips_two_oracle_uf_cma_forgery_prob`: sharper
  bounds accounting for `h' i = 0`, yielding `≥ (1/(L₀+1) + (L₀/(L₀+1)) * (L₁/(L₁+1))^M₂)^M₁`
  under uniform `H₁` (exceeding `2^(-54)` even for the binary-challenge row `(1, 1, 128, 1, 1, 1)`).
- `csips_full_bulletin_board_uf_cma_forgery_prob`: the same `≥ (L₁ / (L₁ + 1)) ^ (M₁ * M₂)`
  bound in the full two-stage `ProxyShareVer + ProxySigVer` ROM experiment.
- `csips_proxy_share_one_query_forgery_prob` & `csips_full_impersonation_two_query_prob`:
  1-query proxy-share forgery without `SK_A` (`≥ (L₁ / (L₁ + 1)) ^ (M₁ * M₂)`) and 2-query full
  impersonation without `SK_A` or `SK_B` (`≥ (L₁ / (L₁ + 1)) ^ (2 * M₁ * M₂)`), refuting
  Verifiability, Undeniability, and Identifiability (`main.tex:628-634`).
- `csips_not_uf_cma_asymptotic` & `csips_not_uf_cma_of_security_relation`: asymptotic
  non-negligibility (`¬ IsNegligible adv`) for any parameter family satisfying `L₁ = 2 ^ γ₁ - 1`
  and `M₁ * M₂ * γ₁ = λ` with `γ₁ ≥ max 2 (log₂ λ)`, refuting the UF-CMA security claim
  (`main.tex:349-355, 610-626`).
-/

public section

namespace Papers.arxiv_2407_13318

open scoped NNReal ENNReal
open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.ROMSignature

/-! ### Sound Intermediate Security Lemmas (`main.tex:619-625`) -/

/-- Three-hop hybrid game triangle inequality (`main.tex:619-622`):
`|Prob(Game³) - Prob(Game⁰)| ≤ |Prob(Game⁰) - Prob(Game¹)| + |Prob(Game¹) - Prob(Game²)| +
|Prob(Game²) - Prob(Game³)|`. -/
theorem hybrid_game_triangle_ineq (g₀ g₁ g₂ g₃ : Game) :
    Game.advantage g₀ g₃ ≤
      Game.advantage g₀ g₁ + Game.advantage g₁ g₂ + Game.advantage g₂ g₃ := by
  let games : ℕ → Game := fun k ↦
    match k with
    | 0 => g₀
    | 1 => g₁
    | 2 => g₂
    | _ => g₃
  have h := Game.advantage_hybrid_le_sum games 3
  simpa [games, Finset.sum_range_succ, add_assoc] using h

/-- If the three adjacent hybrid game hops are bounded by negligible functions `ε₁, ε₂, ε₃`, then
the overall distance `|Prob(Game³) - Prob(Game⁰)|` is negligible (`main.tex:623`). -/
theorem hybrid_game_negligible_bound {G₀ G₁ G₂ G₃ : ℕ → Game} {ε₁ ε₂ ε₃ : ℕ → ℝ≥0}
    (h₁ : IsNegligible ε₁) (h₂ : IsNegligible ε₂) (h₃ : IsNegligible ε₃)
    (hb₁ : ∀ n, Game.advantage (G₀ n) (G₁ n) ≤ ε₁ n)
    (hb₂ : ∀ n, Game.advantage (G₁ n) (G₂ n) ≤ ε₂ n)
    (hb₃ : ∀ n, Game.advantage (G₂ n) (G₃ n) ≤ ε₃ n) :
    IsNegligible (fun n ↦ Game.advantage (G₀ n) (G₃ n)) := by
  refine Cslib.Crypto.negligible_of_le (isNegligible_add_three h₁ h₂ h₃) fun n ↦ ?_
  calc
    Game.advantage (G₀ n) (G₃ n)
        ≤ Game.advantage (G₀ n) (G₁ n) + Game.advantage (G₁ n) (G₂ n) +
            Game.advantage (G₂ n) (G₃ n) :=
          hybrid_game_triangle_ineq (G₀ n) (G₁ n) (G₂ n) (G₃ n)
    _ ≤ ε₁ n + ε₂ n + ε₃ n := add_le_add (add_le_add (hb₁ n) (hb₂ n)) (hb₃ n)

/-- **Contrasting-transcript GAIP extraction (`main.tex:625`)**: if two valid CSI-PS transcripts
`σ₁ = (D₁, η₁)` and `σ₂ = (D₂, η₂)` yield the same commitment curves `Y` under `pkB` and `h'`, and
satisfy `D₁ p = 0` and `D₂ p ≠ 0` at some coordinate `p = (i, j)`, then
`A.idealEval (η₂ p - η₁ p)` is an exact GAIP solution for `(E₀, curveAt A pkB (h' p.1))`. -/
theorem extract_gaip_of_contrasting_transcripts {G E : Type*} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (pkB : PublicKey P E) (h' : H1Digest P)
    (Y : Fin P.M₁ × Fin P.M₂ → E) {σ₁ σ₂ : ProxySignature P} {p : Fin P.M₁ × Fin P.M₂}
    (h₁ : proxySigVerifyCurves A pkB h' σ₁ = Y)
    (h₂ : proxySigVerifyCurves A pkB h' σ₂ = Y)
    (hD₁ : σ₁.challenge p = 0) (hD₂ : σ₂.challenge p ≠ 0) :
    IsGAIPSolution A A.baseCurve (curveAt A pkB (h' p.1))
      (A.idealEval (σ₂.response p - σ₁.response p)) := by
  have hp₁ : A.act (σ₁.response p) (curveAt A pkB (h' p.1)) = Y p := by
    rw [← proxySigVerifyCurves_apply_eq_zero A pkB h' σ₁ hD₁, h₁]
  have hp₂ : A.act (σ₂.response p) A.baseCurve = Y p := by
    rw [← proxySigVerifyCurves_apply_ne_zero A pkB h' σ₂ hD₂, h₂]
  obtain ⟨g, hg⟩ := A.exists_vact A.baseCurve (curveAt A pkB (h' p.1))
  rw [isGAIPSolution_iff]
  have heq : A.vact (A.idealEval (σ₁.response p) + g) A.baseCurve =
      A.vact (A.idealEval (σ₂.response p)) A.baseCurve := by
    rw [A.vact_add, hg, ← A.act_eq_vact, ← A.act_eq_vact, hp₁, hp₂]
  have hsum : A.idealEval (σ₁.response p) + g = A.idealEval (σ₂.response p) :=
    A.vact_injective heq
  have hsub : A.idealEval (σ₂.response p - σ₁.response p) = g := by
    rw [map_sub]
    exact sub_eq_of_eq_add' hsum.symm
  rw [hsub, hg]

/-- **Non-zero challenge collision yields zero key information**: whenever two valid transcripts
have `D₁ p ≠ 0` and `D₂ p ≠ 0` (even if `D₁ p ≠ D₂ p`, the generic case for `L₁ ≥ 2`), their
responses satisfy `[η₂ p - η₁ p] = 0` in `G`, revealing nothing about `pkB` or `SK_B`. -/
theorem same_nonzero_branch_uninformative {G E : Type*} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (pkB : PublicKey P E) (h' : H1Digest P)
    (Y : Fin P.M₁ × Fin P.M₂ → E) {σ₁ σ₂ : ProxySignature P} {p : Fin P.M₁ × Fin P.M₂}
    (h₁ : proxySigVerifyCurves A pkB h' σ₁ = Y)
    (h₂ : proxySigVerifyCurves A pkB h' σ₂ = Y)
    (hD₁ : σ₁.challenge p ≠ 0) (hD₂ : σ₂.challenge p ≠ 0) :
    A.idealEval (σ₂.response p - σ₁.response p) = 0 := by
  have hp₁ : A.act (σ₁.response p) A.baseCurve = Y p := by
    rw [← proxySigVerifyCurves_apply_ne_zero A pkB h' σ₁ hD₁, h₁]
  have hp₂ : A.act (σ₂.response p) A.baseCurve = Y p := by
    rw [← proxySigVerifyCurves_apply_ne_zero A pkB h' σ₂ hD₂, h₂]
  have heq : A.idealEval (σ₂.response p) = A.idealEval (σ₁.response p) :=
    A.act_injective (hp₂.trans hp₁.symm)
  rw [map_sub, heq, sub_self]

/-- **Zero-index collapse**: when `h' p.1 = 0`, `curveAt A pkB 0 = E₀`, so `proxySigVerifyCurves`
evaluates `[η p] E₀` regardless of whether `D p = 0` or `D p ≠ 0`. -/
theorem zero_index_branch_uninformative {G E : Type*} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (pkB : PublicKey P E) (h' : H1Digest P)
    (σ : ProxySignature P) (p : Fin P.M₁ × Fin P.M₂) (hz : h' p.1 = 0) :
    proxySigVerifyCurves A pkB h' σ p = A.act (σ.response p) A.baseCurve := by
  by_cases h0 : σ.challenge p = 0
  · rw [proxySigVerifyCurves_apply_eq_zero A pkB h' σ h0, hz, curveAt_zero]
  · exact proxySigVerifyCurves_apply_ne_zero A pkB h' σ h0

/-! ### Exact Combinatorial Measure of Non-Zero Challenges -/

/-- The subset of challenges `D : Fin M₁ × Fin M₂ → Fin (L₁ + 1)` that are non-zero on every
coordinate in `S`. -/
def activeNonzeroChallenges (P : CSIPSParams) (S : Finset (Fin P.M₁ × Fin P.M₂)) :
    Finset (Challenge P) :=
  Fintype.piFinset fun p ↦
    if p ∈ S then (Finset.univ : Finset (Fin (P.L₁ + 1))).erase 0 else Finset.univ

theorem mem_activeNonzeroChallenges {P : CSIPSParams} {S : Finset (Fin P.M₁ × Fin P.M₂)}
    {D : Challenge P} :
    D ∈ activeNonzeroChallenges P S ↔ ∀ p ∈ S, D p ≠ 0 := by
  simp only [activeNonzeroChallenges, Fintype.mem_piFinset]
  constructor
  · intro h p hp
    have := h p
    simp only [hp, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at this
    exact this
  · intro h p
    split_ifs with hp
    · exact Finset.mem_erase.mpr ⟨h p hp, Finset.mem_univ _⟩
    · exact Finset.mem_univ _

/-- Exact cardinality of `activeNonzeroChallenges P S`:
`L₁ ^ |S| * (L₁ + 1) ^ (M₁ * M₂ - |S|)`. -/
theorem card_activeNonzeroChallenges (P : CSIPSParams) (S : Finset (Fin P.M₁ × Fin P.M₂)) :
    (activeNonzeroChallenges P S).card =
      P.L₁ ^ S.card * (P.L₁ + 1) ^ (P.M₁ * P.M₂ - S.card) := by
  rw [activeNonzeroChallenges, Fintype.card_piFinset]
  have hterm : ∀ p : Fin P.M₁ × Fin P.M₂,
      (if p ∈ S then (Finset.univ : Finset (Fin (P.L₁ + 1))).erase 0 else Finset.univ).card =
        if p ∈ S then P.L₁ else P.L₁ + 1 := by
    intro p
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    · rw [Finset.card_fin]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun p ↦ p ∈ S).card = S.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (Finset.univ.filter fun p ↦ p ∉ S).card = P.M₁ * P.M₂ - S.card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin P.M₁ × Fin P.M₂))) (p := fun p ↦ p ∈ S)
    rw [h1, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hadd
    omega
  rw [h1, h2]

private lemma card_activeNonzero_mul_inv (P : CSIPSParams) (S : Finset (Fin P.M₁ × Fin P.M₂)) :
    ((activeNonzeroChallenges P S).card : ℝ≥0∞) * (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹ =
      ((P.L₁ : ℝ≥0∞) / (P.L₁ + 1)) ^ S.card := by
  rw [card_activeNonzeroChallenges]
  have hcard : Fintype.card (Challenge P) = (P.L₁ + 1) ^ (P.M₁ * P.M₂) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hSle : S.card ≤ P.M₁ * P.M₂ := by
    calc S.card ≤ (Finset.univ : Finset (Fin P.M₁ × Fin P.M₂)).card := Finset.card_le_univ S
      _ = P.M₁ * P.M₂ := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
  have hsplit : (P.L₁ + 1) ^ (P.M₁ * P.M₂) =
      (P.L₁ + 1) ^ S.card * (P.L₁ + 1) ^ (P.M₁ * P.M₂ - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hSle]
  rw [hcard, hsplit]
  set d : ℝ≥0∞ := (P.L₁ : ℝ≥0∞) + 1
  have hd0 : d ≠ 0 := by positivity
  have hdtop : d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
  have hpow0 : d ^ (P.M₁ * P.M₂ - S.card) ≠ 0 := pow_ne_zero _ hd0
  have hpowtop : d ^ (P.M₁ * P.M₂ - S.card) ≠ ⊤ := ENNReal.pow_ne_top hdtop
  push_cast
  rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hd0)) (Or.inl (ENNReal.pow_ne_top hdtop))]
  calc
    (P.L₁ : ℝ≥0∞) ^ S.card * d ^ (P.M₁ * P.M₂ - S.card) *
        ((d ^ S.card)⁻¹ * (d ^ (P.M₁ * P.M₂ - S.card))⁻¹)
        = (P.L₁ : ℝ≥0∞) ^ S.card * (d ^ S.card)⁻¹ *
          (d ^ (P.M₁ * P.M₂ - S.card) * (d ^ (P.M₁ * P.M₂ - S.card))⁻¹) := by ring
    _ = (P.L₁ : ℝ≥0∞) ^ S.card * (d ^ S.card)⁻¹ * 1 := by
          rw [ENNReal.mul_inv_cancel hpow0 hpowtop]
    _ = ((P.L₁ : ℝ≥0∞) / d) ^ S.card := by
          rw [mul_one, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Exact probability that a uniformly random challenge `D : Challenge P` is non-zero on every
coordinate in `S`: `((L₁ : ℝ≥0∞) / (L₁ + 1)) ^ S.card`. -/
theorem uniform_activeNonzero_prob_ennreal (P : CSIPSParams) (S : Finset (Fin P.M₁ × Fin P.M₂)) :
    ((PMF.uniformOfFintype (Challenge P)).map
      fun D ↦ decide (∀ p ∈ S, D p ≠ 0)) true =
      ((P.L₁ : ℝ≥0∞) / (P.L₁ + 1)) ^ S.card := by
  rw [PMF.map_apply, tsum_fintype, ← card_activeNonzero_mul_inv P S]
  trans (∑ _D ∈ activeNonzeroChallenges P S, (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹)
  · have hfilt : (Finset.univ.filter fun D : Challenge P ↦ true = decide (∀ p ∈ S, D p ≠ 0)) =
        activeNonzeroChallenges P S := by
      ext D
      simp [mem_activeNonzeroChallenges]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases hD : true = decide (∀ p ∈ S, D p ≠ 0)
    · simp only [hD, ↓reduceIte, PMF.uniformOfFintype_apply]
    · simp only [hD, ↓reduceIte]
  · rw [Finset.sum_const, nsmul_eq_mul]

private lemma pmf_uniform_bind_true_ge {α : Type*} [Fintype α] [Nonempty α]
    (f : α → PMF Bool) (S : Finset α)
    (hS : ∀ a ∈ S, f a true = 1) :
    (S.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤ ((PMF.uniformOfFintype α).bind f) true := by
  rw [PMF.bind_apply, tsum_fintype]
  calc
    (S.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹
        = ∑ _a ∈ S, (Fintype.card α : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a ∈ S, PMF.uniformOfFintype α a * f a true := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [PMF.uniformOfFintype_apply, hS a ha, mul_one]
    _ ≤ ∑ a : α, PMF.uniformOfFintype α a * f a true :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le

private lemma succProbability_ge_of_ennreal {g : Game} {r : ℝ≥0}
    (h : (r : ℝ≥0∞) ≤ g true) : r ≤ Game.succProbability g := by
  have hne : g true ≠ ⊤ := PMF.apply_ne_top g true
  rw [Game.succProbability]
  exact_mod_cast ENNReal.toNNReal_mono hne h

private lemma share_beq_sig_false {P : CSIPSParams} {Attr E M : Type}
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M]
    (d : Attr) (X : Fin P.M₁ × Fin P.M₂ → E) (z : ProxyShare P) (m : M)
    (Y : Fin P.M₁ × Fin P.M₂ → E) :
    (CSIPSH2Query.share d X == CSIPSH2Query.sig z m Y) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  cases h

private lemma sig_beq_share_false {P : CSIPSParams} {Attr E M : Type}
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M]
    (z : ProxyShare P) (m : M) (Y : Fin P.M₁ × Fin P.M₂ → E)
    (d : Attr) (X : Fin P.M₁ × Fin P.M₂ → E) :
    (CSIPSH2Query.sig z m Y == CSIPSH2Query.share d X) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  cases h

/-! ### Disproof 1: 1-Query Zero-Key UF-CMA Forgery (`main.tex:121, 164, 610-626, 757`) -/

/-- Explicit zero-signing-query, 1-hash-query `ROMSignature.Forger` against CSI-PS:
it never queries the signing oracle, sets all response vectors to `0 ∈ [-I₁, I₁]^n`, queries `H₂`
once at `.sig zB mStar (fun _ ↦ E₀)`, and outputs `(mStar, some ⟨D, 0⟩)`. -/
@[expose]
noncomputable def zeroKeyForger {G E Attr M : Type} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (zB : ProxyShare P) (mStar : M) :
    Forger (PublicKey P E) M (Option (ProxySignature P))
      (CSIPSH2Query P Attr E M) (Challenge P) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let D ← OracleComp.query
      (spec := ForgerSpec M (CSIPSH2Query P Attr E M) (Option (ProxySignature P)) (Challenge P))
      (.inr (.sig zB mStar (fun _ ↦ A.baseCurve)))
    return (mStar, some ⟨D, fun _ ↦ 0⟩)

/-- `zeroKeyForger` makes `0` signing queries and `1` hash query on every execution path. -/
theorem zeroKeyForger_callBounded {G E Attr M : Type} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (zB : ProxyShare P) (mStar : M) :
    (zeroKeyForger (Attr := Attr) A zB mStar).CallBounded 0 1 := by
  intro pk _
  unfold zeroKeyForger
  let q : M ⊕ CSIPSH2Query P Attr E M :=
    Sum.inr (CSIPSH2Query.sig zB mStar (fun _ ↦ A.baseCurve))
  constructor
  · exact OracleComp.IsCostBounded.bind (n := 0) (m := 0)
      (OracleComp.IsCostBounded.query (cost := signingCost) q)
      fun _ ↦ OracleComp.IsCostBounded.pure _ 0
  · exact OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      (OracleComp.IsCostBounded.query (cost := hashCost) q)
      fun _ ↦ OracleComp.IsCostBounded.pure _ 0

/-- The signature `(D, 0)` produced by `zeroKeyForger` always satisfies the CSI-PS box range
check `σ.InBox` (`η^{(i,j)} ∈ [-I₁, I₁]^n`). -/
theorem zeroKeyForger_sig_inBox {P : CSIPSParams} (D : Challenge P) :
    (⟨D, fun _ ↦ 0⟩ : ProxySignature P).InBox :=
  (ProxySignature.inBox_iff _).mpr fun _ ↦ zero_mem_intBox P.I₁

/-- **Key algebraic property of the zero-key forgery**: whenever `D p ≠ 0` for every coordinate
`p = (i, j)` with `h' i ≠ 0`, `proxySigVerifyCurves` on `⟨D, 0⟩` equals the constant curve array
`fun _ ↦ E₀` (independent of `pkB` and `SK_B`). -/
theorem proxySigVerifyCurves_zero_eq_const {G E : Type*} [AddCommGroup G] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (pkB : PublicKey P E) (h' : H1Digest P) (D : Challenge P)
    (hD : ∀ p : Fin P.M₁ × Fin P.M₂, h' p.1 ≠ 0 → D p ≠ 0) :
    proxySigVerifyCurves A pkB h' ⟨D, fun _ ↦ 0⟩ = fun _ ↦ A.baseCurve := by
  funext p
  by_cases h0 : D p = 0
  · have hzero : h' p.1 = 0 := by
      by_contra hne
      exact hD p hne h0
    rw [proxySigVerifyCurves_apply_eq_zero A pkB h' _ h0, hzero, curveAt_zero, A.act_zero]
  · rw [proxySigVerifyCurves_apply_ne_zero A pkB h' _ h0, A.act_zero]

/-- **Sharper `h'`-aware UF-CMA Refutation**: in the canonical `ROMSignature.eufCmaGame`,
the 0-signing-query, 1-hash-query `zeroKeyForger` succeeds with probability at least
`(L₁ / (L₁ + 1)) ^ (|{i : h' i ≠ 0}| * M₂)` for every CSIDH group action `A`, every parameter set
`P`, every `H₁Sig`, every token `zB`, and every message `mStar`. -/
theorem csips_rom_uf_cma_active_h_forgery_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Sig : ProxyShare P → H1Digest P) (zB : ProxyShare P) (mStar : M) :
    ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^
        ((Finset.univ.filter fun i : Fin P.M₁ ↦ H₁Sig zB i ≠ 0).card * P.M₂) ≤
      Game.succProbability
        (eufCmaGame (csipsROMScheme (Attr := Attr) A H₁Sig zB)
          (zeroKeyForger (Attr := Attr) A zB mStar)) := by
  let S : Finset (Fin P.M₁ × Fin P.M₂) :=
    (Finset.univ.filter fun i : Fin P.M₁ ↦ H₁Sig zB i ≠ 0) ×ˢ (Finset.univ : Finset (Fin P.M₂))
  have hScard : S.card = (Finset.univ.filter fun i : Fin P.M₁ ↦ H₁Sig zB i ≠ 0).card * P.M₂ := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  refine succProbability_ge_of_ennreal ?_
  rw [← hScard, ENNReal.coe_pow, ENNReal.coe_div (by positivity)]
  push_cast
  rw [← card_activeNonzero_mul_inv P S]
  unfold eufCmaGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hkey : ∀ keys : PublicKey P E × SecretKey P,
      ((activeNonzeroChallenges P S).card : ℝ≥0∞) * (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹ ≤
        ((zeroKeyForger (Attr := Attr) A zB mStar).coins.bind fun s ↦
          ((OracleComp.interpret (handler (csipsROMScheme (Attr := Attr) A H₁Sig zB) keys.2)
            ((zeroKeyForger (Attr := Attr) A zB mStar).forge keys.1 s)).run ([], [])).bind
            fun forged ↦
              ((OracleComp.interpret (oracle (Challenge P))
                ((csipsROMScheme (Attr := Attr) A H₁Sig zB).verify keys.1 forged.1.1
                  forged.1.2)).run forged.2.1).bind fun verified ↦
                    PMF.pure (verified.1 && !forged.2.2.contains forged.1.1)) true := by
    intro keys
    simp only [zeroKeyForger, PMF.pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, handler,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    change _ ≤ (((((oracle (Challenge P)
        (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))).run []).bind
        fun answer ↦ PMF.pure (answer.1, (answer.2, ([] : List M)))).bind fun p ↦
        PMF.pure ((mStar, some ⟨p.1, fun _ ↦ 0⟩), p.2)).bind fun forged ↦
        ((OracleComp.interpret (oracle (Challenge P))
          ((csipsROMScheme (Attr := Attr) A H₁Sig zB).verify keys.1 forged.1.1 forged.1.2)).run
          forged.2.1).bind fun verified ↦
            PMF.pure (verified.1 && !forged.2.2.contains forged.1.1)) true
    rw [run_oracle_of_lookup_eq_none (cache := []) rfl]
    simp only [PMF.bind_bind, PMF.pure_bind, List.contains_nil, Bool.not_false, Bool.and_true]
    refine pmf_uniform_bind_true_ge _ (activeNonzeroChallenges P S) fun D hD ↦ ?_
    have hD' : ∀ p : Fin P.M₁ × Fin P.M₂, H₁Sig zB p.1 ≠ 0 → D p ≠ 0 := by
      intro p hp
      exact (mem_activeNonzeroChallenges.mp hD) p (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Finset.mem_univ _⟩)
    have hYbar : proxySigVerifyCurves A keys.1 (H₁Sig zB) ⟨D, fun _ ↦ 0⟩ =
        fun _ ↦ A.baseCurve :=
      proxySigVerifyCurves_zero_eq_const A keys.1 (H₁Sig zB) D hD'
    change (((OracleComp.interpret (oracle (Challenge P))
      (csipsProxySigVerOnlyROM (Attr := Attr) A H₁Sig keys.1 zB mStar ⟨D, fun _ ↦ 0⟩)).run
        [(CSIPSH2Query.sig zB mStar (fun _ ↦ A.baseCurve), D)]).bind fun verified ↦
          PMF.pure verified.1) true = 1
    rw [run_csipsProxySigVerOnlyROM, hYbar]
    have hlook :
        List.lookup (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))
          [(CSIPSH2Query.sig zB mStar (fun _ ↦ A.baseCurve), D)] = some D := by
      simp [List.lookup]
    rw [run_oracle_of_lookup_eq_some hlook, PMF.pure_bind, PMF.pure_bind, PMF.pure_apply]
    simp
  have hsum : ((activeNonzeroChallenges P S).card : ℝ≥0∞) *
      (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹ =
      ∑' keys, (csipsROMScheme (Attr := Attr) (M := M) A H₁Sig zB).keyGen keys *
        (((activeNonzeroChallenges P S).card : ℝ≥0∞) *
          (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹) := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum, PMF.bind_apply]
  exact tsum_le_tsum fun keys ↦ mul_le_mul_of_nonneg_left (hkey keys) zero_le

/-- **Main UF-CMA Refutation (`main.tex:121, 164, 610-626, 757`)**:
for *every* CSIDH group action `A`, *every* parameter set `P`, *every* hash function `H₁Sig`,
*every* token `zB`, and *every* fresh message `mStar`, the 0-signing-query, 1-hash-query
`zeroKeyForger` succeeds in `ROMSignature.eufCmaGame` with probability at least
`(L₁ / (L₁ + 1)) ^ (M₁ * M₂)`. -/
theorem csips_rom_uf_cma_one_query_forgery_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Sig : ProxyShare P → H1Digest P) (zB : ProxyShare P) (mStar : M) :
    ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (P.M₁ * P.M₂) ≤
      Game.succProbability
        (eufCmaGame (csipsROMScheme (Attr := Attr) A H₁Sig zB)
          (zeroKeyForger (Attr := Attr) A zB mStar)) := by
  have hle :
      (Finset.univ.filter fun i : Fin P.M₁ ↦ H₁Sig zB i ≠ 0).card * P.M₂ ≤ P.M₁ * P.M₂ := by
    refine Nat.mul_le_mul_right P.M₂ ?_
    calc (Finset.univ.filter fun i : Fin P.M₁ ↦ H₁Sig zB i ≠ 0).card
        ≤ (Finset.univ : Finset (Fin P.M₁)).card := Finset.card_filter_le _ _
      _ = P.M₁ := by rw [Finset.card_univ, Fintype.card_fin]
  have hratio : (P.L₁ : ℝ≥0) / (P.L₁ + 1) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.succ_pos P.L₁)]
    exact le_add_of_nonneg_right zero_le_one
  exact (pow_le_pow_of_le_one zero_le hratio hle).trans
    (csips_rom_uf_cma_active_h_forgery_prob A H₁Sig zB mStar)

/-! ### Disproof 2: Uniform `H₁` Average Bound (`L₁ = 1, L₀ = 1`) -/

/-- Exact expectation of `r ^ |{i : h' i ≠ 0}|` over a uniformly random
`h' : Fin M₁ → Fin (L₀ + 1)`: `(1 / (L₀ + 1) + (L₀ / (L₀ + 1)) * r) ^ M₁`. -/
theorem avg_pow_card_nonzero_h1 (P : CSIPSParams) (r : ℝ≥0) :
    ((Fintype.card (H1Digest P) : ℝ≥0)⁻¹) *
      ∑ h' : H1Digest P, r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card =
      ((1 : ℝ≥0) / (P.L₀ + 1) + (P.L₀ : ℝ≥0) / (P.L₀ + 1) * r) ^ P.M₁ := by
  have hprod : ∀ h' : H1Digest P,
      r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card =
        ∏ i : Fin P.M₁, if h' i = 0 then (1 : ℝ≥0) else r := by
    intro h'
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hprod]
  rw [← Fintype.prod_sum
    (fun (_ : Fin P.M₁) (x : Fin (P.L₀ + 1)) ↦ if x = 0 then (1 : ℝ≥0) else r)]
  have hcoord : ∑ x : Fin (P.L₀ + 1), (if x = 0 then (1 : ℝ≥0) else r) =
      1 + (P.L₀ : ℝ≥0) * r := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h0 : (Finset.univ.filter fun x : Fin (P.L₀ + 1) ↦ x = 0).card = 1 := by
      rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton]
    have hne : (Finset.univ.filter fun x : Fin (P.L₀ + 1) ↦ ¬x = 0).card = P.L₀ := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (P.L₀ + 1)))) (p := fun x ↦ x = 0)
      rw [h0, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [h0, hne, Nat.cast_one, one_mul]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (H1Digest P) : ℝ≥0) = ((P.L₀ : ℝ≥0) + 1) ^ P.M₁ := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard, ← inv_pow, ← mul_pow]
  congr 1
  rw [mul_add, ← div_eq_inv_mul, ← mul_assoc, ← div_eq_inv_mul]

/-- **Two-oracle (`H₁` and `H₂` both random) UF-CMA Refutation**: when `H₁(z_B, pp)` is also
modeled as a uniformly random digest in `Fin (L₀ + 1)^{M₁}` (with `Ê₀ = E₀`), the zero-key
1-query forger achieves success probability at least
`(1 / (L₀ + 1) + (L₀ / (L₀ + 1)) * (L₁ / (L₁ + 1)) ^ M₂) ^ M₁`.
Even for Table 2 Row 1 `(1, 1, 128, 1, 1, 1)` where `L₁ = 1`, this gives `(3/4) ^ 128 > 2 ^ (-54)`.
-/
theorem csips_two_oracle_uf_cma_forgery_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (zB : ProxyShare P) (mStar : M) :
    ((1 : ℝ≥0) / (P.L₀ + 1) +
        (P.L₀ : ℝ≥0) / (P.L₀ + 1) * ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ P.M₂) ^ P.M₁ ≤
      Game.succProbability
        ((PMF.uniformOfFintype (H1Digest P)).bind fun h' ↦
          eufCmaGame (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
            (zeroKeyForger (Attr := Attr) A zB mStar)) := by
  let r : ℝ≥0 := ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ P.M₂
  rw [← avg_pow_card_nonzero_h1 P r]
  refine succProbability_ge_of_ennreal ?_
  rw [PMF.bind_apply, tsum_fintype]
  have h1 : ∀ h' : H1Digest P,
      ((r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card : ℝ≥0) : ℝ≥0∞) ≤
        eufCmaGame (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
          (zeroKeyForger (Attr := Attr) A zB mStar) true := by
    intro h'
    have hact := csips_rom_uf_cma_active_h_forgery_prob (Attr := Attr) A (fun _ ↦ h') zB mStar
    have hpow : r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card =
        ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^
          ((Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card * P.M₂) := by
      dsimp only [r]
      rw [← pow_mul, mul_comm]
    rw [hpow]
    have hge : ((Game.succProbability
        (eufCmaGame (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
          (zeroKeyForger (Attr := Attr) A zB mStar)) : ℝ≥0) : ℝ≥0∞) =
        eufCmaGame (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
          (zeroKeyForger (Attr := Attr) A zB mStar) true :=
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
    rw [← hge]
    exact ENNReal.coe_le_coe.mpr hact
  calc
    (((Fintype.card (H1Digest P) : ℝ≥0)⁻¹ *
        ∑ h' : H1Digest P, r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card : ℝ≥0) :
        ℝ≥0∞)
        = (Fintype.card (H1Digest P) : ℝ≥0∞)⁻¹ *
          ∑ h' : H1Digest P,
            ((r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero),
            ENNReal.coe_natCast]
          push_cast
          rfl
    _ = ∑ h' : H1Digest P, (Fintype.card (H1Digest P) : ℝ≥0∞)⁻¹ *
          ((r ^ (Finset.univ.filter fun i : Fin P.M₁ ↦ h' i ≠ 0).card : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ h' : H1Digest P, PMF.uniformOfFintype (H1Digest P) h' *
          eufCmaGame (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
            (zeroKeyForger (Attr := Attr) A zB mStar) true := by
          refine Finset.sum_le_sum fun h' _ ↦ ?_
          rw [PMF.uniformOfFintype_apply]
          exact mul_le_mul_of_nonneg_left (h1 h') zero_le

/-! ### Disproof 3: Proxy Share Forgery & Full Impersonation (`main.tex:628-634`) -/

/-- 1-query zero-key proxy-share forgery experiment against `csipsProxyShareVerROM` starting from an
empty `H₂` random-oracle cache (without knowing `SK_A`): the adversary sets `y = 0`, queries `H₂`
once on `.share dB (fun _ ↦ E₀)`, and checks whether `zB = (C, 0)` passes `ProxyShareVer`. -/
noncomputable def proxyShareForgeryGame {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P)
    (pkA : PublicKey P E) (dB : Attr) : PMF Bool := do
  let res ← (oracle (Challenge P)
    (CSIPSH2Query.share (M := M) dB (fun _ ↦ A.baseCurve))).run []
  let zB : ProxyShare P := ⟨res.1, fun _ ↦ 0⟩
  let ver ← (OracleComp.interpret (oracle (Challenge P))
    (csipsProxyShareVerROM (M := M) A H₁Share pkA dB zB)).run res.2
  return ver.1

/-- **Refutation of Verifiability (`main.tex:630`)**: without knowing `SK_A`, a 1-query
adversary forges a valid delegation token `(dB, zB)` (with `zB.InBox`) passing
`csipsProxyShareVerROM` with probability at least `(L₁ / (L₁ + 1)) ^ (M₁ * M₂)`. -/
theorem csips_proxy_share_one_query_forgery_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P)
    (pkA : PublicKey P E) (dB : Attr) :
    ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (P.M₁ * P.M₂) ≤
      Game.succProbability (proxyShareForgeryGame (M := M) A H₁Share pkA dB) := by
  let S : Finset (Fin P.M₁ × Fin P.M₂) := Finset.univ
  have hScard : S.card = P.M₁ * P.M₂ := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine succProbability_ge_of_ennreal ?_
  rw [← hScard, ENNReal.coe_pow, ENNReal.coe_div (by positivity)]
  push_cast
  rw [← card_activeNonzero_mul_inv P S]
  unfold proxyShareForgeryGame
  rw [run_oracle_of_lookup_eq_none (cache := []) rfl]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine pmf_uniform_bind_true_ge _ (activeNonzeroChallenges P S) fun C hC ↦ ?_
  have hXbar : proxyShareVerifyCurves A pkA (H₁Share dB) ⟨C, fun _ ↦ 0⟩ =
      fun _ ↦ A.baseCurve := by
    funext p
    have hne : C p ≠ 0 := (mem_activeNonzeroChallenges.mp hC) p (Finset.mem_univ p)
    rw [proxyShareVerifyCurves_apply_ne_zero A pkA (H₁Share dB) _ hne, A.act_zero]
  rw [run_csipsProxyShareVerROM, hXbar]
  have hlook :
      List.lookup (CSIPSH2Query.share (P := P) (M := M) dB (fun _ ↦ A.baseCurve))
        [(CSIPSH2Query.share (P := P) (M := M) dB (fun _ ↦ A.baseCurve), C)] = some C := by
    simp [List.lookup]
  rw [run_oracle_of_lookup_eq_some hlook, PMF.pure_bind, PMF.pure_bind, PMF.pure_apply]
  simp

/-- Full two-stage zero-key impersonation experiment (starting from an empty `H₂` cache, knowing
only `(pkA, pkB, dB, mStar)` and neither `SK_A` nor `SK_B`, with no pre-existing delegation token):
in 2 `H₂` queries, the adversary forges both a proxy share `zB = (C, 0)` and a proxy signature
`σ = (D, 0)` and passes the full two-stage `csipsProxySigVerROM`. -/
noncomputable def fullImpersonationGame {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P) (H₁Sig : ProxyShare P → H1Digest P)
    (pkA pkB : PublicKey P E) (dB : Attr) (mStar : M) : PMF Bool := do
  let res₁ ← (oracle (Challenge P)
    (CSIPSH2Query.share (M := M) dB (fun _ ↦ A.baseCurve))).run []
  let zB : ProxyShare P := ⟨res₁.1, fun _ ↦ 0⟩
  let res₂ ← (oracle (Challenge P)
    (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))).run res₁.2
  let σ : ProxySignature P := ⟨res₂.1, fun _ ↦ 0⟩
  let ver ← (OracleComp.interpret (oracle (Challenge P))
    (csipsProxySigVerROM A H₁Share H₁Sig pkA pkB dB zB mStar σ)).run res₂.2
  return ver.1

/-- **Refutation of Verifiability, Undeniability, and Identifiability (`main.tex:628-634`)**:
without knowing `SK_A` or `SK_B` and without any bulletin-board token, a 2-query adversary forges
both a valid delegation token `(dB, zB)` and a valid proxy signature `σ` passing the full two-stage
`csipsProxySigVerROM` with probability at least `(L₁ / (L₁ + 1)) ^ (2 * M₁ * M₂)`. -/
theorem csips_full_impersonation_two_query_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P) (H₁Sig : ProxyShare P → H1Digest P)
    (pkA pkB : PublicKey P E) (dB : Attr) (mStar : M) :
    ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (2 * (P.M₁ * P.M₂)) ≤
      Game.succProbability (fullImpersonationGame A H₁Share H₁Sig pkA pkB dB mStar) := by
  let S : Finset (Fin P.M₁ × Fin P.M₂) := Finset.univ
  have hScard : S.card = P.M₁ * P.M₂ := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let p₁ : ℝ≥0∞ :=
    ((activeNonzeroChallenges P S).card : ℝ≥0∞) * (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹
  have hp₁ : p₁ = ((P.L₁ : ℝ≥0∞) / (P.L₁ + 1)) ^ (P.M₁ * P.M₂) := by
    rw [← hScard]
    exact card_activeNonzero_mul_inv P S
  refine succProbability_ge_of_ennreal ?_
  have hpow : ((((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (2 * (P.M₁ * P.M₂)) : ℝ≥0) : ℝ≥0∞) = p₁ * p₁ := by
    rw [hp₁, ← pow_add, ← two_mul, ENNReal.coe_pow, ENNReal.coe_div (by positivity)]
    push_cast
    rfl
  rw [hpow]
  unfold fullImpersonationGame
  rw [run_oracle_of_lookup_eq_none (cache := []) rfl]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ C ∈ activeNonzeroChallenges P S,
      p₁ ≤ (((oracle (Challenge P)
        (CSIPSH2Query.sig (Attr := Attr) ⟨C, fun _ ↦ 0⟩ mStar (fun _ ↦ A.baseCurve))).run
          [(CSIPSH2Query.share dB (fun _ ↦ A.baseCurve), C)]).bind fun res₂ ↦
        ((OracleComp.interpret (oracle (Challenge P))
          (csipsProxySigVerROM A H₁Share H₁Sig pkA pkB dB ⟨C, fun _ ↦ 0⟩ mStar
            ⟨res₂.1, fun _ ↦ 0⟩)).run res₂.2).bind fun ver ↦ PMF.pure ver.1) true := by
    intro C hC
    have hmiss : List.lookup (CSIPSH2Query.sig (Attr := Attr) ⟨C, fun _ ↦ 0⟩ mStar
        (fun _ ↦ A.baseCurve)) [(CSIPSH2Query.share dB (fun _ ↦ A.baseCurve), C)] = none := by
      simp [List.lookup, sig_beq_share_false]
    rw [run_oracle_of_lookup_eq_none hmiss, PMF.bind_bind]
    simp only [PMF.pure_bind]
    refine pmf_uniform_bind_true_ge _ (activeNonzeroChallenges P S) fun D hD ↦ ?_
    have hXbar : proxyShareVerifyCurves A pkA (H₁Share dB) ⟨C, fun _ ↦ 0⟩ =
        fun _ ↦ A.baseCurve := by
      funext p
      have hne : C p ≠ 0 := (mem_activeNonzeroChallenges.mp hC) p (Finset.mem_univ p)
      rw [proxyShareVerifyCurves_apply_ne_zero A pkA (H₁Share dB) _ hne, A.act_zero]
    have hYbar : proxySigVerifyCurves A pkB (H₁Sig ⟨C, fun _ ↦ 0⟩) ⟨D, fun _ ↦ 0⟩ =
        fun _ ↦ A.baseCurve :=
      proxySigVerifyCurves_zero_eq_const A pkB (H₁Sig ⟨C, fun _ ↦ 0⟩) D
        fun p _ ↦ (mem_activeNonzeroChallenges.mp hD) p (Finset.mem_univ p)
    have hlookShare :
        List.lookup (CSIPSH2Query.share (M := M) dB (fun _ ↦ A.baseCurve))
          [(CSIPSH2Query.sig ⟨C, fun _ ↦ 0⟩ mStar (fun _ ↦ A.baseCurve), D),
           (CSIPSH2Query.share dB (fun _ ↦ A.baseCurve), C)] = some C := by
      simp [List.lookup, share_beq_sig_false]
    have hlookSig :
        List.lookup (CSIPSH2Query.sig (Attr := Attr) ⟨C, fun _ ↦ 0⟩ mStar (fun _ ↦ A.baseCurve))
          [(CSIPSH2Query.sig ⟨C, fun _ ↦ 0⟩ mStar (fun _ ↦ A.baseCurve), D),
           (CSIPSH2Query.share dB (fun _ ↦ A.baseCurve), C)] = some D := by
      simp [List.lookup]
    rw [run_csipsProxySigVerROM, run_csipsProxyShareVerROM, hXbar,
      run_oracle_of_lookup_eq_some hlookShare, PMF.pure_bind, PMF.pure_bind]
    simp only [decide_true, ↓reduceIte]
    rw [run_csipsProxySigVerOnlyROM, hYbar, run_oracle_of_lookup_eq_some hlookSig,
      PMF.pure_bind, PMF.pure_bind, PMF.pure_apply]
    simp
  calc
    p₁ * p₁
        = ∑ _C ∈ activeNonzeroChallenges P S, (Fintype.card (Challenge P) : ℝ≥0∞)⁻¹ * p₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          dsimp only [p₁]
          ring
    _ ≤ ∑ C ∈ activeNonzeroChallenges P S, PMF.uniformOfFintype (Challenge P) C *
          (((oracle (Challenge P)
            (CSIPSH2Query.sig (Attr := Attr) ⟨C, fun _ ↦ 0⟩ mStar (fun _ ↦ A.baseCurve))).run
              [(CSIPSH2Query.share dB (fun _ ↦ A.baseCurve), C)]).bind fun res₂ ↦
            ((OracleComp.interpret (oracle (Challenge P))
              (csipsProxySigVerROM A H₁Share H₁Sig pkA pkB dB ⟨C, fun _ ↦ 0⟩ mStar
                ⟨res₂.1, fun _ ↦ 0⟩)).run res₂.2).bind fun ver ↦ PMF.pure ver.1) true := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          rw [PMF.uniformOfFintype_apply]
          exact mul_le_mul_of_nonneg_left (hinner C hC) zero_le
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le

/-- Full two-stage bulletin-board UF-CMA experiment: starting from a shared `H₂` cache `cacheInit`
in which the delegation token `(dB, zB)` was generated, the 1-query zero-key forger queries `H₂`
once on `.sig zB mStar (fun _ ↦ E₀)` and runs full two-stage `csipsProxySigVerROM`. -/
noncomputable def fullBulletinBoardForgeryGame {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P) (H₁Sig : ProxyShare P → H1Digest P)
    (pkA pkB : PublicKey P E) (dB : Attr)
    (cacheInit : List (CSIPSH2Query P Attr E M × Challenge P))
    (zB : ProxyShare P) (mStar : M) : PMF Bool := do
  let res ← (oracle (Challenge P)
    (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))).run cacheInit
  let σ : ProxySignature P := ⟨res.1, fun _ ↦ 0⟩
  let ver ← (OracleComp.interpret (oracle (Challenge P))
    (csipsProxySigVerROM A H₁Share H₁Sig pkA pkB dB zB mStar σ)).run res.2
  return ver.1

/-- **Full two-stage bulletin-board UF-CMA Refutation**: given *any* pre-existing cache `cacheInit`
in which the bulletin-board token `(dB, zB)` is recorded as valid (`List.lookup (.share dB Xbar)
cacheInit = some zB.challenge`) and `.sig zB mStar (fun _ ↦ E₀)` is fresh, the 1-query zero-key
forger passes full two-stage `csipsProxySigVerROM` with probability at least
`(L₁ / (L₁ + 1)) ^ (M₁ * M₂)`. -/
theorem csips_full_bulletin_board_uf_cma_forgery_prob {G E Attr M : Type} [AddCommGroup G]
    [DecidableEq Attr] [DecidableEq E] [DecidableEq M] {P : CSIPSParams}
    (A : CSIDHAction G E P.n) (H₁Share : Attr → H1Digest P) (H₁Sig : ProxyShare P → H1Digest P)
    (pkA pkB : PublicKey P E) (dB : Attr)
    (cacheInit : List (CSIPSH2Query P Attr E M × Challenge P))
    (zB : ProxyShare P) (mStar : M)
    (htoken : List.lookup
      (CSIPSH2Query.share (M := M) dB (proxyShareVerifyCurves A pkA (H₁Share dB) zB))
      cacheInit = some zB.challenge)
    (hfresh : List.lookup
      (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))
      cacheInit = none) :
    ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (P.M₁ * P.M₂) ≤
      Game.succProbability
        (fullBulletinBoardForgeryGame A H₁Share H₁Sig pkA pkB dB cacheInit zB mStar) := by
  let S : Finset (Fin P.M₁ × Fin P.M₂) := Finset.univ
  have hScard : S.card = P.M₁ * P.M₂ := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine succProbability_ge_of_ennreal ?_
  rw [← hScard, ENNReal.coe_pow, ENNReal.coe_div (by positivity)]
  push_cast
  rw [← card_activeNonzero_mul_inv P S]
  unfold fullBulletinBoardForgeryGame
  rw [run_oracle_of_lookup_eq_none hfresh]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine pmf_uniform_bind_true_ge _ (activeNonzeroChallenges P S) fun D hD ↦ ?_
  have hYbar : proxySigVerifyCurves A pkB (H₁Sig zB) ⟨D, fun _ ↦ 0⟩ = fun _ ↦ A.baseCurve :=
    proxySigVerifyCurves_zero_eq_const A pkB (H₁Sig zB) D
      fun p _ ↦ (mem_activeNonzeroChallenges.mp hD) p (Finset.mem_univ p)
  have hlookShare :
      List.lookup (CSIPSH2Query.share (P := P) (M := M) dB
          (proxyShareVerifyCurves A pkA (H₁Share dB) zB))
        ((CSIPSH2Query.sig zB mStar (fun _ ↦ A.baseCurve), D) :: cacheInit) =
      some zB.challenge := by
    simp [List.lookup, share_beq_sig_false, htoken]
  have hlookSig :
      List.lookup (CSIPSH2Query.sig (Attr := Attr) zB mStar (fun _ ↦ A.baseCurve))
        ((CSIPSH2Query.sig zB mStar (fun _ ↦ A.baseCurve), D) :: cacheInit) = some D := by
    simp [List.lookup]
  rw [run_csipsProxySigVerROM, run_csipsProxyShareVerROM,
    run_oracle_of_lookup_eq_some hlookShare, PMF.pure_bind, PMF.pure_bind]
  simp only [decide_true, ↓reduceIte]
  rw [run_csipsProxySigVerOnlyROM, hYbar, run_oracle_of_lookup_eq_some hlookSig,
    PMF.pure_bind, PMF.pure_bind, PMF.pure_apply]
  simp

/-! ### Disproof 4: Asymptotic Non-Negligibility (`main.tex:349-355, 610-626`) -/

/-- Bernoulli lower bound on the 1-query forgery probability: whenever `2 * M₁ * M₂ ≤ L₁ + 1`,
`((L₁ : ℝ≥0) / (L₁ + 1)) ^ (M₁ * M₂) ≥ 1 / 2`. -/
theorem half_le_one_query_forgery_prob (P : CSIPSParams) (h : 2 * (P.M₁ * P.M₂) ≤ P.L₁ + 1) :
    (1 : ℝ≥0) / 2 ≤ ((P.L₁ : ℝ≥0) / (P.L₁ + 1)) ^ (P.M₁ * P.M₂) := by
  have hpos : (0 : ℝ) < (P.L₁ : ℝ) + 1 := by positivity
  have hreal : (1 : ℝ) / 2 ≤ ((P.L₁ : ℝ) / ((P.L₁ : ℝ) + 1)) ^ (P.M₁ * P.M₂) := by
    have hsplit : (P.L₁ : ℝ) / ((P.L₁ : ℝ) + 1) = 1 + -(1 / ((P.L₁ : ℝ) + 1)) := by
      field_simp
      ring
    have hge_neg2 : -(2 : ℝ) ≤ -(1 / ((P.L₁ : ℝ) + 1)) := by
      have h1 : (1 : ℝ) / ((P.L₁ : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hpos]
        linarith [Nat.cast_nonneg (α := ℝ) P.L₁]
      linarith
    have hbern := one_add_mul_le_pow hge_neg2 (P.M₁ * P.M₂)
    rw [← hsplit] at hbern
    have hmul : ((P.M₁ * P.M₂ : ℕ) : ℝ) * (1 / ((P.L₁ : ℝ) + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have h' : (2 * (P.M₁ * P.M₂ : ℕ) : ℝ) ≤ (P.L₁ : ℝ) + 1 := by exact_mod_cast h
      linarith
    linarith
  exact_mod_cast hreal

/-- **Asymptotic UF-CMA Disproof (`main.tex:349-355, 610-626`)**:
for *any* asymptotic parameter family `P : ℕ → CSIPSParams` satisfying `2 * (M₁ * M₂) ≤ 2 ^ γ₁`
eventually, the 0-signing-query, 1-hash-query `zeroKeyForger` achieves UF-CMA advantage at least
`1 / 2` eventually; hence the advantage is **not negligible** (`¬ IsNegligible`), refuting the
UF-CMA security claim unconditionally under standard Lean axioms. -/
theorem csips_not_uf_cma_asymptotic {G E Attr M : ℕ → Type}
    [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (Attr k)]
    [∀ k, DecidableEq (E k)] [∀ k, DecidableEq (M k)]
    (P : ℕ → CSIPSParams)
    (A : ∀ k, CSIDHAction (G k) (E k) (P k).n)
    (H₁Sig : ∀ k, ProxyShare (P k) → H1Digest (P k))
    (zB : ∀ k, ProxyShare (P k)) (mStar : ∀ k, M k)
    (hparam : ∀ᶠ k in Filter.atTop, 2 * ((P k).M₁ * (P k).M₂) ≤ 2 ^ (P k).γ₁) :
    ¬ IsNegligible (fun k ↦
      Game.succProbability
        (eufCmaGame (csipsROMScheme (Attr := Attr k) (A k) (H₁Sig k) (zB k))
          (zeroKeyForger (Attr := Attr k) (A k) (zB k) (mStar k)))) := by
  refine not_isNegligible_of_eventually_ge_const (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hparam] with k hk
  rw [← (P k).L₁_add_one] at hk
  exact (half_le_one_query_forgery_prob (P k) hk).trans
    (csips_rom_uf_cma_one_query_forgery_prob (A k) (H₁Sig k) (zB k) (mStar k))

/-- Corollary specialized directly to the paper's security-parameter relation
`M₁ * M₂ * γ₁ = λ` (`main.tex:648-649`): whenever `2 ≤ γ₁(λ)` and `λ ≤ γ₁(λ) * 2 ^ (γ₁(λ) - 1)`
eventually (for example, `γ₁(λ) ≥ max 2 (⌈log₂ λ⌉ + 1)`), CSI-PS is not UF-CMA secure. -/
theorem csips_not_uf_cma_of_security_relation {G E Attr M : ℕ → Type}
    [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (Attr k)]
    [∀ k, DecidableEq (E k)] [∀ k, DecidableEq (M k)]
    (P : ℕ → CSIPSParams)
    (A : ∀ k, CSIDHAction (G k) (E k) (P k).n)
    (H₁Sig : ∀ k, ProxyShare (P k) → H1Digest (P k))
    (zB : ∀ k, ProxyShare (P k)) (mStar : ∀ k, M k)
    (hrel : ∀ᶠ k in Filter.atTop, (P k).M₁ * (P k).M₂ * (P k).γ₁ = k)
    (hγ : ∀ᶠ k in Filter.atTop, 2 ≤ (P k).γ₁ ∧ k ≤ (P k).γ₁ * 2 ^ ((P k).γ₁ - 1)) :
    ¬ IsNegligible (fun k ↦
      Game.succProbability
        (eufCmaGame (csipsROMScheme (Attr := Attr k) (A k) (H₁Sig k) (zB k))
          (zeroKeyForger (Attr := Attr k) (A k) (zB k) (mStar k)))) := by
  refine csips_not_uf_cma_asymptotic P A H₁Sig zB mStar ?_
  filter_upwards [hrel, hγ] with k hk ⟨hγ2, hbound⟩
  have hpow : 2 * 2 ^ ((P k).γ₁ - 1) = 2 ^ (P k).γ₁ := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ (P k).γ₁), pow_succ, mul_comm]
  have hmul : 2 * ((P k).M₁ * (P k).M₂) * (P k).γ₁ ≤ 2 ^ (P k).γ₁ * (P k).γ₁ := by
    calc
      2 * ((P k).M₁ * (P k).M₂) * (P k).γ₁
          = 2 * ((P k).M₁ * (P k).M₂ * (P k).γ₁) := by ring
      _ = 2 * k := by rw [hk]
      _ ≤ 2 * ((P k).γ₁ * 2 ^ ((P k).γ₁ - 1)) := Nat.mul_le_mul_left 2 hbound
      _ = (2 * 2 ^ ((P k).γ₁ - 1)) * (P k).γ₁ := by ring
      _ = 2 ^ (P k).γ₁ * (P k).γ₁ := by rw [hpow]
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- **Asymptotic Disproof of Verifiability (`main.tex:630`)**:
for any asymptotic parameter family satisfying `2 * (M₁ * M₂) ≤ 2 ^ γ₁` eventually, the 1-query
zero-key proxy-share forger succeeds against `ProxyShareVer` without knowing `SK_A` with
probability at least `1 / 2` eventually; hence the advantage is **not negligible**. -/
theorem csips_not_verifiable_asymptotic {G E Attr M : ℕ → Type}
    [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (Attr k)]
    [∀ k, DecidableEq (E k)] [∀ k, DecidableEq (M k)]
    (P : ℕ → CSIPSParams)
    (A : ∀ k, CSIDHAction (G k) (E k) (P k).n)
    (H₁Share : ∀ k, Attr k → H1Digest (P k))
    (pkA : ∀ k, PublicKey (P k) (E k)) (dB : ∀ k, Attr k)
    (hparam : ∀ᶠ k in Filter.atTop, 2 * ((P k).M₁ * (P k).M₂) ≤ 2 ^ (P k).γ₁) :
    ¬ IsNegligible (fun k ↦
      Game.succProbability
        (proxyShareForgeryGame (M := M k) (A k) (H₁Share k) (pkA k) (dB k))) := by
  refine not_isNegligible_of_eventually_ge_const (c := (1 : ℝ≥0) / 2) (by norm_num) ?_
  filter_upwards [hparam] with k hk
  rw [← (P k).L₁_add_one] at hk
  exact (half_le_one_query_forgery_prob (P k) hk).trans
    (csips_proxy_share_one_query_forgery_prob (M := M k) (A k) (H₁Share k) (pkA k) (dB k))

/-- **Asymptotic Disproof of Undeniability and Identifiability (`main.tex:628-629`)**:
for any asymptotic parameter family satisfying `2 * (M₁ * M₂) ≤ 2 ^ γ₁` eventually, the 2-query
full impersonation adversary knowing neither `SK_A` nor `SK_B` passes the full two-stage
`ProxySigVer` with probability at least `1 / 4` eventually; hence the advantage is
**not negligible**. -/
theorem csips_not_undeniable_asymptotic {G E Attr M : ℕ → Type}
    [∀ k, AddCommGroup (G k)] [∀ k, DecidableEq (Attr k)]
    [∀ k, DecidableEq (E k)] [∀ k, DecidableEq (M k)]
    (P : ℕ → CSIPSParams)
    (A : ∀ k, CSIDHAction (G k) (E k) (P k).n)
    (H₁Share : ∀ k, Attr k → H1Digest (P k))
    (H₁Sig : ∀ k, ProxyShare (P k) → H1Digest (P k))
    (pkA pkB : ∀ k, PublicKey (P k) (E k)) (dB : ∀ k, Attr k) (mStar : ∀ k, M k)
    (hparam : ∀ᶠ k in Filter.atTop, 2 * ((P k).M₁ * (P k).M₂) ≤ 2 ^ (P k).γ₁) :
    ¬ IsNegligible (fun k ↦
      Game.succProbability
        (fullImpersonationGame (A k) (H₁Share k) (H₁Sig k) (pkA k) (pkB k) (dB k) (mStar k))) := by
  refine not_isNegligible_of_eventually_ge_const (c := (1 : ℝ≥0) / 4) (by norm_num) ?_
  filter_upwards [hparam] with k hk
  rw [← (P k).L₁_add_one] at hk
  have hhalf := half_le_one_query_forgery_prob (P k) hk
  have hsq : (1 : ℝ≥0) / 4 ≤
      (((P k).L₁ : ℝ≥0) / ((P k).L₁ + 1)) ^ (2 * ((P k).M₁ * (P k).M₂)) := by
    have hmul : (1 : ℝ≥0) / 4 = ((1 : ℝ≥0) / 2) * ((1 : ℝ≥0) / 2) := by norm_num
    rw [hmul, two_mul, pow_add]
    exact mul_le_mul' hhalf hhalf
  exact hsq.trans
    (csips_full_impersonation_two_query_prob (A k) (H₁Share k) (H₁Sig k) (pkA k) (pkB k) (dB k)
      (mStar k))

end Papers.arxiv_2407_13318
