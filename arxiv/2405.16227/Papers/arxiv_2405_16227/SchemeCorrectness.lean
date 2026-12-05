module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, Maksym
   Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov, "SIGNLINE: Digital signature scheme
   based on linear equations cryptosystem", arXiv:2405.16227, https://arxiv.org/abs/2405.16227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16227.Defs
public import Papers.arxiv_2405_16227.LogarithmicSignature
public import Papers.arxiv_2405_16227.LinearSystem
import CslibFrontier.Probability.PMF.Support
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# SIGNLINE Verification Correctness and Joint Non-Vacuity (`arXiv:2405.16227` §3.2 Steps 2, 4, 5)

This module proves the algebraic cancellation and completeness theorems for SIGNLINE (§3.2 Steps
2, 4, 5, `paper.md:162–308`) and constructs unconditional, concrete, non-degenerate joint
inhabitants of all standing key-generation hypotheses on the paper's actual `k = 4, L = 8, K = 16`
grid over `GaloisField 2 8` (`m = 8`):

* `eval_gamma_add_lambda`: exact cancellation `γ_p(R_p) + λ_p(R_p) = G_p(R_p) + 𝒯_p`
  (`paper.md:320`).
* `verifyD_eq_linApply_evalG`: Step 5 cancellation identity `D_l = W_l + V_l = ∑_{p ∈ S_l} G_p(R_p)`
  under `A 𝒯 = 0` (`paper.md:293–298, 301`).
* `verifyD_signDet` and `verify_signDet`: deterministic session-key recovery and verification
  correctness (`paper.md:298, 304–307`).
* `signlineScheme_correct`: completeness `Cslib.Crypto.Signature.Scheme.Correct` for the
  probabilistic `Cslib.Crypto.Signature.Scheme` instantiation of SIGNLINE.
* `exists_validSecretKey_grid4_type2` and `exists_validSecretKey_grid4_type4`: unconditional
  non-degenerate joint witnesses on `GaloisField 2 8` with `grid4System8`, nonzero `totalTauShift`,
  nontrivial Step-1 noise and permutations, and every standing validity constraint simultaneously
  inhabited.
-/

public section

namespace Papers.arxiv_2405_16227

open Cslib.Crypto

/-! ### Algebraic Masking Cancellation and Verification Completeness (§3.2 Steps 4–5) -/

section MaskCancellation

variable {F I : Type*} {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}

/-- Evaluation of the public key array `γ_p` equals `G_p(R_p) + α_p(R_p)` (`paper.md:187,294`). -/
theorem eval_gamma_eq [AddCommMonoid F] (sk : SecretKey F I s r) (p : I)
    (R : ArrayInput (s p) (r p)) :
    (sk.toPublicKey.gamma p).eval R = sk.evalG p R + (sk.alpha p).eval R := by
  simp only [BlockArray.eval_eq_sum, SecretKey.toPublicKey_gamma_entry, SecretKey.evalG_eq,
    SecretKey.totalTShift_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Evaluation of the public key array `λ_p` equals `α_p(R_p) + 𝒯_p` (`paper.md:188,295`). -/
theorem eval_lambda_eq [AddCommMonoid F] (sk : SecretKey F I s r) (p : I)
    (R : ArrayInput (s p) (r p)) :
    (sk.toPublicKey.lambda p).eval R = (sk.alpha p).eval R + sk.totalTauShift p := by
  simp only [BlockArray.eval_eq_sum, SecretKey.toPublicKey_lambda_entry,
    SecretKey.totalTauShift_eq, Finset.sum_add_distrib]

/-- **Public-key masking cancellation (`paper.md:320`)**:
adding `γ_p(R_p)` and `λ_p(R_p)` cancels the random array `α_p(R_p)` completely, leaving
`G_p(R_p) + 𝒯_p`. -/
theorem eval_gamma_add_lambda [AddCommGroup F] [Module (ZMod 2) F] (sk : SecretKey F I s r)
    (p : I) (R : ArrayInput (s p) (r p)) :
    (sk.toPublicKey.gamma p).eval R + (sk.toPublicKey.lambda p).eval R =
      sk.evalG p R + sk.totalTauShift p := by
  rw [eval_gamma_eq, eval_lambda_eq]
  calc
    (sk.evalG p R + (sk.alpha p).eval R) + ((sk.alpha p).eval R + sk.totalTauShift p)
      = sk.evalG p R + ((sk.alpha p).eval R + (sk.alpha p).eval R) + sk.totalTauShift p := by abel
    _ = sk.evalG p R + sk.totalTauShift p := by rw [add_self_zmod2, add_zero]

end MaskCancellation

section Correctness

variable {F M I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
variable {L : ℕ} (spec : LinearSystemSpec I L)
variable {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}

/-- **Step 5 verification identity (`paper.md:293–298, 301`)**:
whenever the dependent shifts satisfy `A 𝒯 = 0`, `D = W + V` evaluates to `A G(R)` for every
signature tuple `R`. -/
theorem verifyD_eq_linApply_evalG {sk : SecretKey F I s r}
    (htau : linApply spec.eqMatrix sk.totalTauShift = 0) (R : SignatureTuple I s r) :
    verifyD spec sk.toPublicKey R = linApply spec.eqMatrix (fun p ↦ sk.evalG p (R p)) := by
  rw [verifyD_eq, verifyW_eq, verifyV_eq, ← linApply_add]
  have hsum :
      (fun p ↦ (sk.toPublicKey.gamma p).eval (R p)) +
        (fun p ↦ (sk.toPublicKey.lambda p).eval (R p)) =
        (fun p ↦ sk.evalG p (R p)) + sk.totalTauShift := by
    funext p
    exact eval_gamma_add_lambda sk p (R p)
  rw [hsum, linApply_add, htau, add_zero]

/-- **Session-key recovery (`paper.md:298`)**:
computing `D = W + V` on a signature produced by `signDet` with session key `v` recovers `v`. -/
theorem verifyD_signDet (h : HashFn F M I spec s r) {sk : SecretKey F I s r}
    (hvalid : sk.IsValid spec) (x : M) (v : Fin L → F) :
    verifyD spec sk.toPublicKey (signDet spec h sk hvalid.beta_isLogSig x v) = v := by
  rw [verifyD_eq_linApply_evalG spec hvalid.tau_linear_zero, spec.linApply_eq_iff,
    signDet_evalG_depPart]
  congr 3
  funext p
  rw [LinearSystemSpec.freePart_apply]
  have hp : signDet spec h sk hvalid.beta_isLogSig x v p.1 = h x v p := by
    rw [← LinearSystemSpec.freePart_apply spec (signDet spec h sk hvalid.beta_isLogSig x v) p]
    exact congrFun (signDet_freePart spec h sk hvalid.beta_isLogSig x v) p
  rw [hp]

/-- **Deterministic verification correctness (`paper.md:304–307`)**:
every signature generated by `signDet` under a valid key pair passes `verify`. -/
theorem verify_signDet (h : HashFn F M I spec s r) {sk : SecretKey F I s r}
    (hvalid : sk.IsValid spec) (x : M) (v : Fin L → F) :
    verify spec h sk.toPublicKey x (signDet spec h sk hvalid.beta_isLogSig x v) = true := by
  rw [verify_eq_true_iff, verifyD_signDet spec h hvalid x v, signDet_freePart]

end Correctness

/-- **Completeness of SIGNLINE as a `Cslib.Crypto.Signature.Scheme` (`paper.md:259–308`)**:
for any probabilistic key generator whose support consists of matched valid pairs
`(sk.toPublicKey, ⟨sk, hvalid⟩)`, the SIGNLINE signature scheme is correct. -/
theorem signlineScheme_correct {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (keyGen : Cslib.ProbComp
      (PublicKey F I s r × { sk : SecretKey F I s r // sk.IsValid spec }))
    (hsupp : ∀ keys ∈ (Cslib.ProbComp.eval keyGen).support, keys.1 = keys.2.1.toPublicKey) :
    (signlineScheme spec h keyGen).Correct := by
  intro keys hkeys x σ hσ
  rw [signlineScheme_keyGen] at hkeys
  rw [signlineScheme_sign, Cslib.ProbComp.eval_bind, PMF.mem_support_bind_iff] at hσ
  rcases hσ with ⟨v, _, hv⟩
  rw [Cslib.ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv
  rw [signlineScheme_verify, hsupp keys hkeys, hv]
  exact verify_signDet spec h keys.2.2 x v

/-! ### Unconditional Non-Degenerate Joint Witnesses on `GaloisField 2 8` (`k = 4, L = 8`) -/

private theorem exists_ne_zero_and_ne {F : Type*} [Fintype F] [Zero F]
    (hcard : 4 ≤ Fintype.card F) (a : F) : ∃ b : F, b ≠ 0 ∧ b ≠ a := by
  classical
  have hlt : ({(0 : F), a} : Finset F).card < (Finset.univ : Finset F).card := by
    have hle : ({(0 : F), a} : Finset F).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact ⟨b, hb.1, hb.2⟩

private theorem exists_nonzero_sum_eq {F : Type*} [Fintype F]
    [AddCommGroup F] [Module (ZMod 2) F] (hcard : 4 ≤ Fintype.card F) :
    ∀ {s : ℕ}, 2 ≤ s → ∀ c : F, ∃ f : Fin s → F, (∀ j, f j ≠ 0) ∧ ∑ j, f j = c
  | 0, hs, _ => by omega
  | 1, hs, _ => by omega
  | 2, _, c => by
    obtain ⟨u, hu0, huc⟩ := exists_ne_zero_and_ne hcard c
    refine ⟨![u, c + u], ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hu0
      · change c + u ≠ 0
        intro h0
        have heq : u = c := by
          have := (add_eq_iff_eq_add_zmod2 c u 0).mp h0
          simpa using this.symm
        exact huc heq
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm c u, add_add_cancel_left_zmod2]
  | n + 3, _, c => by
    obtain ⟨u, hu0, _⟩ := exists_ne_zero_and_ne hcard (0 : F)
    obtain ⟨f, hf_ne, hf_sum⟩ := exists_nonzero_sum_eq hcard (s := n + 2) (by omega) (c + u)
    refine ⟨Fin.cons u f, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa using hu0
      · intro i; simpa using hf_ne i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hf_sum, add_comm c u, add_add_cancel_left_zmod2]

/-- Canonical `𝔽₂`-basis of `GaloisField 2 m` for any `m ≠ 0`. -/
noncomputable def galoisBasis {m : ℕ} (hm : m ≠ 0) :
    Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 m) (GaloisField.finrank 2 hm)

/-- Construct a non-degenerate `SecretKey.IsValid` witness over `GaloisField 2 m` (`m ≥ 2`) for
any `LinearSystemSpec` with at least one free index (`L < |I|`) and any bijective array family
with `s p ≥ 2` blocks, featuring a **nonzero** dependent shift vector `sk.totalTauShift ≠ 0`. -/
theorem exists_validSecretKey_of_betas {I : Type*} [Fintype I] [DecidableEq I]
    {L m : ℕ} (hm : 2 ≤ m) (spec : LinearSystemSpec I L) (hfree : Nonempty spec.FreeIdx)
    {s : I → ℕ} (hs : ∀ p, 2 ≤ s p) {r : (p : I) → Fin (s p) → ℕ}
    (beta : (p : I) → BlockArray (GaloisField 2 m) (s p) (r p))
    (hbeta : ∀ p, (beta p).IsLogSignature) :
    ∃ sk : SecretKey (GaloisField 2 m) I s r,
      sk.beta = beta ∧ sk.IsValid spec ∧ sk.totalTauShift ≠ 0 := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hfin : Finite (GaloisField 2 m) :=
    (Nat.card_pos_iff.mp (by rw [GaloisField.card 2 m hm0]; exact Nat.two_pow_pos m)).2
  let instFin : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcard : 4 ≤ Fintype.card (GaloisField 2 m) := by
    have hc : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m hm0
    rw [Nat.card_eq_fintype_card] at hc
    rw [hc]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hm)
  -- Pick a nonzero solution `targetTau` in `ker(spec.eqMatrix)` by setting free coordinates to `1`.
  let tauFree : spec.FreeIdx → GaloisField 2 m := fun _ ↦ 1
  let targetTau : I → GaloisField 2 m :=
    spec.combine (linApply spec.depMatrix⁻¹ (0 + linApply spec.freeMatrix tauFree)) tauFree
  have htau_ker : linApply spec.eqMatrix targetTau = 0 := by
    rw [spec.linApply_eq_iff, spec.depPart_combine, spec.freePart_combine]
  have htau_ne : targetTau ≠ 0 := by
    obtain ⟨p₀⟩ := hfree
    intro h0
    have hval := congrFun h0 p₀.1
    simp only [targetTau, LinearSystemSpec.combine_free, Pi.zero_apply, tauFree] at hval
    exact one_ne_zero hval
  -- Realize each `targetTau p` as a sum of `s p ≥ 2` nonzero block shifts `tauShift p`.
  have htau_exists : ∀ p : I,
      ∃ f : Fin (s p) → GaloisField 2 m, (∀ j, f j ≠ 0) ∧ ∑ j, f j = targetTau p :=
    fun p ↦ exists_nonzero_sum_eq hcard (hs p) (targetTau p)
  let tauShift : (p : I) → Fin (s p) → GaloisField 2 m := fun p ↦ (htau_exists p).choose
  have htau_ne_zero : ∀ p j, tauShift p j ≠ 0 := fun p ↦ (htau_exists p).choose_spec.1
  have htau_sum : ∀ p, ∑ j, tauShift p j = targetTau p := fun p ↦ (htau_exists p).choose_spec.2
  -- Choose `tShift p j ≠ 0` and `tShift p j ≠ tauShift p j`.
  have ht_exists : ∀ (p : I) (j : Fin (s p)),
      ∃ x : GaloisField 2 m, x ≠ 0 ∧ x ≠ tauShift p j :=
    fun p j ↦ exists_ne_zero_and_ne hcard (tauShift p j)
  let tShift : (p : I) → Fin (s p) → GaloisField 2 m := fun p j ↦ (ht_exists p j).choose
  have ht_ne_zero : ∀ p j, tShift p j ≠ 0 := fun p j ↦ (ht_exists p j).choose_spec.1
  have ht_ne_tau : ∀ p j, tShift p j ≠ tauShift p j := fun p j ↦ (ht_exists p j).choose_spec.2
  let alpha : (p : I) → BlockArray (GaloisField 2 m) (s p) (r p) :=
    fun _ ↦ ⟨fun _ _ ↦ 1⟩
  let sk : SecretKey (GaloisField 2 m) I s r := ⟨beta, alpha, tShift, tauShift⟩
  refine ⟨sk, rfl, ?_, ?_⟩
  · refine ⟨hbeta, fun _ _ _ ↦ one_ne_zero, ht_ne_zero, htau_ne_zero, ht_ne_tau, ?_⟩
    have htot : sk.totalTauShift = targetTau := funext fun p ↦ by
      rw [SecretKey.totalTauShift_eq]; exact htau_sum p
    rw [htot]
    exact htau_ker
  · have htot : sk.totalTauShift = targetTau := funext fun p ↦ by
      rw [SecretKey.totalTauShift_eq]; exact htau_sum p
    rw [htot]
    exact htau_ne

/-- **Unconditional non-degenerate joint witness (type `(2, …, 2)`, `k = 4, L = 8, m = 8`)**:
there exists a valid SIGNLINE secret key on the paper's `4 × 4` grid `grid4System8` over
`GaloisField 2 8` whose logarithmic signatures are generated by `step1Type2` with nonzero noise
and non-identity permutations, and whose dependent shift vector `sk.totalTauShift` is nonzero. -/
theorem exists_validSecretKey_grid4_type2 :
    ∃ sk : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 8) (fun _ _ ↦ 2),
      sk.IsValid grid4System8 ∧ sk.totalTauShift ≠ 0 := by
  let e := galoisBasis (m := 8) (by decide)
  let noise : TriangularNoise 8 := fun _ _ _ ↦ 1
  let πB : Equiv.Perm (Fin 8) := Equiv.swap 0 1
  let πR : Fin 8 → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.swap 0 1
  let beta : Fin 4 × Fin 4 → BlockArray (GaloisField 2 8) 8 (fun _ ↦ 2) :=
    fun _ ↦ step1Type2 e noise πB πR 1 (LinearEquiv.refl (ZMod 2) _) (fun _ ↦ 1)
  have hbeta : ∀ p, (beta p).IsLogSignature :=
    fun _ ↦ step1Type2_isLogSignature e noise πB πR 1 (LinearEquiv.refl (ZMod 2) _) (fun _ ↦ 1)
  have hfree : Nonempty grid4System8.FreeIdx :=
    Fintype.card_pos_iff.mp (by rw [grid4System8.card_freeIdx]; decide)
  obtain ⟨sk, _, hvalid, htau⟩ :=
    exists_validSecretKey_of_betas (m := 8) (by decide) grid4System8 hfree
      (s := fun _ ↦ 8) (fun _ ↦ by decide) beta hbeta
  exact ⟨sk, hvalid, htau⟩

/-- **Unconditional non-degenerate joint witness (Step-1 type `(4, 4, 4, 4)`, `k = 4, L = 8`)**:
there exists a valid SIGNLINE secret key on `grid4System8` over `GaloisField 2 8` (`m = 8`) whose
arrays are produced by the full Step-1 pipeline `step1Type4` (`ρ₁`–`ρ₇`, with nonzero noise and
non-identity `S₄` record permutations), satisfying both `sk.IsValid grid4System8` and
`BlockSumZero`, with nonzero `sk.totalTauShift`. -/
theorem exists_validSecretKey_grid4_type4 :
    ∃ sk : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 4) (fun _ _ ↦ 4),
      sk.IsValid grid4System8 ∧ (∀ p, BlockSumZero (sk.beta p)) ∧ sk.totalTauShift ≠ 0 := by
  let e := galoisBasis (m := 8) (by decide)
  let noise : TriangularNoise 8 := fun _ _ _ ↦ 1
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let π₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let πR : Fin 4 → Equiv.Perm (Fin 4) := fun _ ↦ Equiv.swap 0 3
  let beta : Fin 4 × Fin 4 → BlockArray (GaloisField 2 8) 4 (fun _ ↦ 4) :=
    fun _ ↦ step1Type4 e noise π₁ π₂ πR 1 (LinearEquiv.refl (ZMod 2) _) (fun _ ↦ 1)
  have hbeta : ∀ p, (beta p).IsLogSignature :=
    fun _ ↦ step1Type4_isLogSignature e noise π₁ π₂ πR 1 (LinearEquiv.refl (ZMod 2) _) (fun _ ↦ 1)
  have hzero : ∀ p, BlockSumZero (beta p) :=
    fun _ ↦ step1Type4_blockSumZero e noise π₁ π₂ πR 1 (LinearEquiv.refl (ZMod 2) _) (fun _ ↦ 1)
  have hfree : Nonempty grid4System8.FreeIdx :=
    Fintype.card_pos_iff.mp (by rw [grid4System8.card_freeIdx]; decide)
  obtain ⟨sk, hsk_beta, hvalid, htau⟩ :=
    exists_validSecretKey_of_betas (m := 8) (by decide) grid4System8 hfree
      (s := fun _ ↦ 4) (fun _ ↦ by decide) beta hbeta
  exact ⟨sk, hvalid, hsk_beta ▸ hzero, htau⟩

end Papers.arxiv_2405_16227
