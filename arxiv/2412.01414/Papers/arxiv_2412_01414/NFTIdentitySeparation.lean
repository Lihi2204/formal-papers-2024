module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.NFTCalculi
import Papers.arxiv_2412_01414.NFTRussellSymmetry

/-!
# Theorem 5 Identity Separation and `ValidNFTwoLL` Sharpness

Formalizes the third structural separation around **Theorem 5**
(`main.tex`, lines 1105–1109, `arXiv:2412.01414`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without assuming `[Subsingleton P]`:

- `russellParamEqSeq`: the sequent `a = b ⇒ {x : ¬(x ∈ x) ∧ x = a} = {x : ¬(x ∈ x) ∧ x = b}`,
  which is cut-free provable in `GPCI` (and hence in `GPCI + nfTennantAxioms`) via a single
  unrestricted `(2LL)` equality step substituting inside an unstratified set-abstract, yet admits
  no `ValidNFTwoLL` derivation in `GPCI + nfTennantAxioms` and is therefore unprovable in both
  `GTNF` and `GTNF'`.

## Main declarations

- `russellParamEqSeq`, `russellParamEqSeq_def`: separating sequent for unrestricted `(2LL)` vs
  `ValidNFTwoLL` and `GTNF` / `GTNF'`.
- `gpci_proves_russellParamEqSeq`, `gpci_nfTennant_proves_russellParamEqSeq`: cut-free proofs in
  `GPCI` and `GPCI + nfTennantAxioms`.
- `not_validNFTwoLL_russellParamEqSeq`, `not_gtnf_proves_russellParamEqSeq`,
  `not_gtnfPrime_proves_russellParamEqSeq`: semantic refutation showing every `GPCI + nfTennant`
  proof violates `ValidNFTwoLL` and that `GTNF` and `GTNF'` cannot prove `russellParamEqSeq`.
- `fpAr`, `gpci_valid_proves_foreign_pred_cong`, `not_gtnf_proves_foreign_pred_cong`,
  `not_gtnfPrime_proves_foreign_pred_cong`: drop-one sharpness of `[Subsingleton P]` in
  `gtnf_adequacy_iff`, showing a foreign predicate `true ≠ false` makes `a = b, P(a) ⇒ P(b)`
  `ValidNFTwoLL`-provable in `GPCI + nfTennantAxioms` yet unprovable in `GTNF` and `GTNF'`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTIdentitySeparation

variable {P : Type u} {ar : P → ℕ}

/-! ### Separating Sequent and `GPCI` Derivation -/

/-- Witness sequent `a = b ⇒ {x : ¬(x ∈ x) ∧ x = a} = {x : ¬(x ∈ x) ∧ x = b}` separating
unrestricted `(2LL)` in `GPCI` from `ValidNFTwoLL`, `GTNF`, and `GTNF'`. -/
@[expose] def russellParamEqSeq (memPred : P) (hmem : ar memPred = 2) : Sequent P ar :=
  ⟨{.eq (.param 0) (.param 1)},
    {.eq
      (.tfo 0 (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param 0))))
      (.tfo 0
        (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param 1))))}⟩

/-- Definitional expansion of `russellParamEqSeq`. -/
theorem russellParamEqSeq_def (memPred : P) (hmem : ar memPred = 2) :
    russellParamEqSeq memPred hmem =
      ⟨{.eq (.param 0) (.param 1)},
        {.eq
          (.tfo 0
            (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param 0))))
          (.tfo 0
            (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0)))
              (.eq (.bvar 0) (.param 1))))}⟩ := rfl

private theorem gpci_extra_proves_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2)
    (ax : Set (Sequent P ar)) :
    CutFreeProves ({ GPCI with extraAxioms := ax } : CalcSpec P ar)
      (russellParamEqSeq memPred hmem) := by
  let t₀ : TFOTerm P ar :=
    .tfo 0 (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param 0)))
  let t₁ : TFOTerm P ar :=
    .tfo 0 (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param 1)))
  let φ : TFOFormula P ar :=
    .eq t₀
      (.tfo 0 (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.bvar 1))))
  have ht₀ : LocallyClosedTerm t₀ := by
    rw [locallyClosedTerm_def]; simp [t₀, freeBVarsTerm, freeBVarsFormula]
  have h1 : (1 : ℕ) ∉ freeBVarsTerm t₀ := by rw [ht₀]; simp
  have hi0 : instBVarFormula 1 (.param 0) φ = .eq t₀ t₀ := by
    simp [φ, t₀, instBVarFormula, instBVarTerm]
  have hi1 : instBVarFormula 1 (.param 1) φ = .eq t₀ t₁ := by
    simp [φ, t₁, instBVarFormula, instBVarTerm, instBVarTerm_not_mem h1]
  rw [russellParamEqSeq_def]
  refine ⟨TFODeriv.castSuc (by rw [hi1]; rfl) (.twoLL rfl 1 (.param 0) (.param 1)
    (locallyClosedTerm_param 0) (locallyClosedTerm_param 1) (isAtomic_eq _ _) (.ax _ 0 0)
    (TFODeriv.castSuc (by rw [hi0])
      (.weakL _ (.ref rfl t₀ ht₀ (.ax (.eq t₀ t₀) 0 0)))))⟩

/-- `russellParamEqSeq` is cut-free provable in `GPCI`. -/
theorem gpci_proves_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GPCI (P := P) (ar := ar)) (russellParamEqSeq memPred hmem) :=
  gpci_extra_proves_russellParamEqSeq memPred hmem ∅

/-- `russellParamEqSeq` is cut-free provable in `GPCI + nfTennantAxioms`. -/
theorem gpci_nfTennant_proves_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2) :
    CutFreeProves (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      (russellParamEqSeq memPred hmem) :=
  gpci_extra_proves_russellParamEqSeq memPred hmem _

/-! ### Soundness of `ValidNFTwoLL` Derivations and Separation Proof -/

private theorem toClass_instBVar_topLevel (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) {x : ℕ} {t₁ t₂ s : TFOTerm P ar}
    (hs : IsTopLevelBVar x s)
    (heq : eqVal (s3EvalTerm memPred hmem ρ env t₁) (s3EvalTerm memPred hmem ρ env t₂)) :
    toClass (s3EvalTerm memPred hmem ρ env (instBVarTerm x t₁ s)) =
      toClass (s3EvalTerm memPred hmem ρ env (instBVarTerm x t₂ s)) := by
  rcases hs with rfl | hlc
  · simp only [instBVarTerm, ↓reduceIte]
    exact (eqVal_def _ _).mp heq
  · have hx : x ∉ freeBVarsTerm s := by rw [hlc]; exact Finset.notMem_empty x
    rw [instBVarTerm_not_mem hx, instBVarTerm_not_mem hx]

private theorem s3Eval_sound (memPred : P) (hmem : ar memPred = 2)
    {s : Sequent P ar}
    (d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s}) s)
    (hd : ValidNFTwoLL d) :
    ∀ (ρ : ℕ → ℕ) (env : ℕ → Val P ar), (∀ z, s3ExtClosed (env z)) →
      (∀ ψ ∈ s.ant, s3EvalFormula memPred hmem ρ env ψ) →
        ∃ ψ ∈ s.suc, s3EvalFormula memPred hmem ρ env ψ := by
  induction d with
  | ax φ _ _ =>
    exact fun _ _ _ hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs =>
    rcases hs with h | hax
    · cases h
    · exact fun ρ _ hex _ ↦ s3EvalFormula_nfTennantAxioms memPred hmem ρ hex hax
  | cut _ _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    rcases ih₁ hd.1 ρ env hex (fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))) with
      ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ hd.2 ρ env hex (fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | hΓ'
        · exact hv
        · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΓ'))) with ⟨χ, hχ, hχv⟩
      exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχ), hχv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih =>
    intro ρ env hex hΓ
    exact ih hd ρ env hex fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
  | weakR _ _ ih =>
    intro ρ env hex hΓ
    rcases ih hd ρ env hex hΓ with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    intro ρ env hex hΓ
    exact ih hd ρ env hex fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h'
  | contrR _ _ ih =>
    intro ρ env hex hΓ
    rcases ih hd ρ env hex hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro ρ env hex hΓ
    have hn := hΓ _ (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_neg] at hn
    rcases ih hd ρ env hex fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact False.elim (hn hv)
    · exact ⟨ψ, h', hv⟩
  | @negR φ₀ _ _ _ ih =>
    intro ρ env hex hΓ
    by_cases hφ : s3EvalFormula memPred hmem ρ env φ₀
    · rcases ih hd ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h' with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · exact ⟨_, Multiset.mem_cons_self _ _, by rw [s3EvalFormula_neg]; exact hφ⟩
  | andL _ ih =>
    intro ρ env hex hΓ
    have ha := hΓ _ (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_and] at ha
    exact ih hd ρ env hex fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ha.1
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact ha.2
        · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
  | @andR φ₀ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    rcases ih₁ hd.1 ρ env hex hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ₁
    · rcases ih₂ hd.2 ρ env hex hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ₂
      · exact ⟨_, Multiset.mem_cons_self _ _,
          by rw [s3EvalFormula_and]; exact ⟨hv₁, hv₂⟩⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hΔ₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hΔ₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    have ho := hΓ _ (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_or] at ho
    rcases ho with h₁ | h₂
    · exact ih₁ hd.1 ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · exact ih₂ hd.2 ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @orR φ₀ ψ₀ _ _ _ ih =>
    intro ρ env hex hΓ
    rcases ih hd ρ env hex hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _,
        by rw [s3EvalFormula_or]; exact Or.inl hv⟩
    · rcases Multiset.mem_cons.mp h' with rfl | h''
      · exact ⟨_, Multiset.mem_cons_self _ _,
          by rw [s3EvalFormula_or]; exact Or.inr hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h'', hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    have hi := hΓ _ (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_imp] at hi
    rcases ih₁ hd.1 ρ env hex fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ih₂ hd.2 ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h''
        · exact hi hv
        · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · exact ⟨ψ, h', hv⟩
  | @impR φ₀ ψ₀ _ _ _ ih =>
    intro ρ env hex hΓ
    by_cases hφ : s3EvalFormula memPred hmem ρ env φ₀
    · rcases ih hd ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h' with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _,
          by rw [s3EvalFormula_imp]; exact fun _ ↦ hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · exact ⟨_, Multiset.mem_cons_self _ _,
        by rw [s3EvalFormula_imp]; exact fun h ↦ False.elim (hφ h)⟩
  | @iffL φ₀ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    have hi := hΓ _ (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_iff] at hi
    by_cases hφ : s3EvalFormula memPred hmem ρ env φ₀
    · exact ih₂ hd.2 ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact hi.mp hφ
          · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · have hnψ : ¬ s3EvalFormula memPred hmem ρ env ψ₀ := fun h ↦ hφ (hi.mpr h)
      rcases ih₁ hd.1 ρ env hex fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ) with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact False.elim (hφ hv)
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact False.elim (hnψ hv)
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ₀ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    by_cases hφ : s3EvalFormula memPred hmem ρ env φ₀
    · rcases ih₁ hd.1 ρ env hex fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h' with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _,
          by rw [s3EvalFormula_iff]; exact ⟨fun _ ↦ hv, fun _ ↦ hφ⟩⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases hψ : s3EvalFormula memPred hmem ρ env ψ₀
      · rcases ih₂ hd.2 ρ env hex fun ψ hψ' ↦ by
          rcases Multiset.mem_cons.mp hψ' with rfl | h'
          · exact hψ
          · exact hΓ ψ h' with ⟨ψ, hψ', hv⟩
        rcases Multiset.mem_cons.mp hψ' with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by
            rw [s3EvalFormula_iff]; exact ⟨fun h ↦ False.elim (hφ h), fun _ ↦ hv⟩⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · exact ⟨_, Multiset.mem_cons_self _ _, by
          rw [s3EvalFormula_iff]; exact ⟨fun h ↦ False.elim (hφ h), fun h ↦ False.elim (hψ h)⟩⟩
  | @allL _ x t _ hp φ Γ Δ _ ih =>
    intro ρ env hex hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      rw [s3EvalFormula_all] at hall
      refine ih hd ρ env hex fun ψ hψ ↦ ?_
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s3EvalFormula_instBVar_param memPred hmem ρ env x a φ]
        exact hall (ρ a)
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @allR _ x a φ Γ Δ hfresh _ ih =>
    intro ρ env hex hΓ
    simp only [Finset.mem_union, not_or] at hfresh
    have hall : ∀ d : ℕ, s3EvalFormula memPred hmem ρ (Function.update env x (.par d)) φ ∨
        ∃ ψ ∈ Δ, s3EvalFormula memPred hmem ρ env ψ := by
      intro d
      let ρ' := Function.update ρ a d
      have hΓ' : ∀ ψ ∈ Γ, s3EvalFormula memPred hmem ρ' env ψ := fun ψ hψ ↦
        (s3EvalFormula_congr memPred hmem ψ
          (fun p hp ↦ by
            dsimp only [ρ']
            rw [Function.update_of_ne]
            intro h
            exact hfresh.1.1 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hp⟩))
          (fun _ _ ↦ rfl)).mpr (hΓ ψ hψ)
      rcases ih hd ρ' env hex hΓ' with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · rw [s3EvalFormula_instBVar_param memPred hmem ρ' env x a φ] at hv
        simp only [ρ', Function.update_self] at hv
        left
        exact (s3EvalFormula_congr memPred hmem φ
          (fun p hp ↦ by rw [Function.update_of_ne]; intro h; exact hfresh.2 (h ▸ hp))
          (fun _ _ ↦ rfl)).mp hv
      · right
        refine ⟨ψ, hΔ, (s3EvalFormula_congr memPred hmem ψ
          (fun p hp ↦ by
            dsimp only [ρ']
            rw [Function.update_of_ne]
            intro h
            exact hfresh.1.2 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hΔ, hp⟩))
          (fun _ _ ↦ rfl)).mp hv⟩
    classical
    by_cases hΔ : ∃ ψ ∈ Δ, s3EvalFormula memPred hmem ρ env ψ
    · rcases hΔ with ⟨ψ, hψ, hv⟩; exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · refine ⟨.all x φ, Multiset.mem_cons_self _ _, ?_⟩
      rw [s3EvalFormula_all]
      exact fun d ↦ (hall d).resolve_right hΔ
  | @exL _ x a φ Γ Δ hfresh _ ih =>
    intro ρ env hex hΓ
    simp only [Finset.mem_union, not_or] at hfresh
    have hex_w := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    rw [s3EvalFormula_ex] at hex_w
    rcases hex_w with ⟨d, hdφ⟩
    let ρ' := Function.update ρ a d
    have hΓ' : ∀ ψ ∈ instBVarFormula x (.param a) φ ::ₘ Γ,
        s3EvalFormula memPred hmem ρ' env ψ := fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | hG
      · rw [s3EvalFormula_instBVar_param memPred hmem ρ' env x a φ]
        simp only [ρ', Function.update_self]
        exact (s3EvalFormula_congr memPred hmem φ
          (fun p hp ↦ by rw [Function.update_of_ne]; intro h; exact hfresh.2 (h ▸ hp))
          (fun _ _ ↦ rfl)).mpr hdφ
      · exact (s3EvalFormula_congr memPred hmem ψ
          (fun p hp ↦ by
            dsimp only [ρ']
            rw [Function.update_of_ne]
            intro h
            exact hfresh.1.1 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hG, hp⟩))
          (fun _ _ ↦ rfl)).mpr (hΓ ψ (Multiset.mem_cons_of_mem hG))
    rcases ih hd ρ' env hex hΓ' with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, hψ, (s3EvalFormula_congr memPred hmem ψ
      (fun p hp ↦ by
        dsimp only [ρ']
        rw [Function.update_of_ne]
        intro h
        exact hfresh.1.2 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hp⟩))
      (fun _ _ ↦ rfl)).mp hv⟩
  | @exR _ x t _ hp φ Γ Δ _ ih =>
    intro ρ env hex hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      rcases ih hd ρ env hex hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s3EvalFormula_instBVar_param memPred hmem ρ env x a φ] at hv
        refine ⟨.ex x φ, Multiset.mem_cons_self _ _, ?_⟩
        rw [s3EvalFormula_ex]
        exact ⟨ρ a, hv⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro ρ env hex hΓ
    exact ih hd ρ env hex fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [s3EvalFormula_eq]
        exact eqVal_refl _
      · exact hΓ ψ h'
  | @twoLL _ x t₁ t₂ ht₁ ht₂ φ hatom _ _ _ _ ih₁ ih₂ =>
    intro ρ env hex hΓ
    rcases ih₁ hd.2.1 ρ env hex hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ₁
    · rcases ih₂ hd.2.2 ρ env hex hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ₂
      · refine ⟨instBVarFormula x t₂ φ, Multiset.mem_cons_self _ _, ?_⟩
        cases φ with
        | pred p args =>
          rw [instBVarFormula]
          rw [instBVarFormula] at hv₂
          rw [s3EvalFormula_pred_def] at hv₂
          rw [s3EvalFormula_pred_def]
          classical
          by_cases hpm : p = memPred
          · rw [dite_eq_left hpm] at hv₂
            rw [dite_eq_left hpm]
            rw [s3EvalFormula_eq] at hv₁
            have hev : EquivVal (s3EvalTerm memPred hmem ρ env t₁)
                (s3EvalTerm memPred hmem ρ env t₂) := by
              rw [equivVal_def]
              exact Or.inl ((eqVal_def _ _).mp hv₁)
            have heq_arg : ∀ s : TFOTerm P ar,
                EquivVal (s3EvalTerm memPred hmem ρ env (instBVarTerm x t₁ s))
                  (s3EvalTerm memPred hmem ρ env (instBVarTerm x t₂ s)) := fun s ↦
              equivVal_trans (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht₁ s)
                (equivVal_trans (s3EvalTerm_equivVal memPred hmem ρ (fun z ↦ by
                  by_cases hzx : z = x
                  · subst hzx; simpa using hev
                  · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
                    exact equivVal_refl _) s)
                  (equivVal_symm (s3EvalTerm_instBVar_lc memPred hmem ρ env x ht₂ s)))
            exact (equivVal_memVal (heq_arg _) (heq_arg _)).mp hv₂
          · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hpm] at hv₂
            exact False.elim hv₂
        | eq s₁ s₂ =>
          rw [s3EvalFormula_eq] at hv₁
          have h1 := toClass_instBVar_topLevel memPred hmem ρ env hd.1.1 hv₁
          have h2 := toClass_instBVar_topLevel memPred hmem ρ env hd.1.2 hv₁
          rw [instBVarFormula, s3EvalFormula_eq, eqVal_def] at hv₂ ⊢
          rw [← h1, ← h2]
          exact hv₂
        | neg _ | and _ _ | or _ _ | imp _ _ | iff _ _ | all _ _ | ex _ _ =>
          exact False.elim hatom
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hΔ₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hΔ₁, hv₁⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLLRestricted h
  | oneLL h | ext h
  | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h
  | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h | tennantClassR h
  | tennantClassL1 h | tennantClassL2 h | trRule h | eRule h
  | threeLLPrime h | threeLLPrimeRestricted h => cases h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h | nfTennantR _ h
  | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
  | twoLLDoublePrime _ h => cases h

/-- Separation 3 (**Theorem 5**): no `GPCI + nfTennantAxioms` derivation of `russellParamEqSeq`
satisfies `ValidNFTwoLL`. -/
theorem not_validNFTwoLL_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2)
    (d : TFODeriv (GPCI.withAxioms {s | nfTennantAxioms memPred hmem s})
      (russellParamEqSeq memPred hmem)) :
    ¬ ValidNFTwoLL d := by
  intro hd
  have hΓ : ∀ ψ ∈ (russellParamEqSeq memPred hmem).ant,
      s3EvalFormula memPred hmem id (fun _ ↦ .par 0) ψ := by
    intro ψ hψ
    rw [russellParamEqSeq_def] at hψ
    rcases Multiset.mem_singleton.mp hψ with rfl
    rw [s3EvalFormula_eq, eqVal_def, s3EvalTerm_param, s3EvalTerm_param,
      toClass_par, toClass_par, Sum.inl.injEq]
    simp [parClass_zero, parClass_one]
  rcases s3Eval_sound memPred hmem d hd id (fun _ ↦ .par 0)
      (fun _ ↦ s3ExtClosed_par 0) hΓ with ⟨ψ, hψ, hv⟩
  rw [russellParamEqSeq_def] at hψ
  rcases Multiset.mem_singleton.mp hψ with rfl
  have hun : ∀ a : ℕ, ¬ IsStratTfoBody memPred hmem 0
      (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0))) (.eq (.bvar 0) (.param a))) := by
    intro a hs
    rw [isStratTfoBody_iff, isBoundStratifiedAt_and, isBoundStratifiedAt_neg,
      memAtom_def, isBoundStratifiedAt_pred] at hs
    rcases hs.1 with ⟨hp, l, h0, h1⟩
    simp only [Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero] at h0 h1
    rw [isBoundStratifiedTermAt_bvar] at h0 h1
    have h0' : (-1 : ℤ) = l := h0 (Finset.mem_singleton_self 0)
    have h1' : (-1 : ℤ) = l + 1 := h1 (Finset.mem_singleton_self 0)
    omega
  have hneg : ∀ a : ℕ, s3EvalTerm memPred hmem id (fun _ ↦ .par 0)
      (.tfo 0 (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0)))
        (.eq (.bvar 0) (.param a)))) =
      .unstrat 0 (semFormula {0} id (fun _ ↦ .par 0)
        (.and (.neg (memAtom memPred hmem (.bvar 0) (.bvar 0)))
          (.eq (.bvar 0) (.param a)))) := by
    intro a
    rw [s3EvalTerm_tfo_def]
    split_ifs with h
    · exact False.elim (hun a h.1)
    · rfl
  rw [s3EvalFormula_eq, eqVal_def, hneg 0, hneg 1, toClass_unstrat, toClass_unstrat,
    Sum.inr.injEq, Prod.mk.injEq] at hv
  have hsem := congrArg (fun f ↦ match f with
    | .and _ (.eq _ (.val (.par n))) => n
    | _ => 99) hv.2
  simp only [semFormula_and, semFormula_eq, semTerm_param, id_eq] at hsem
  exact Nat.zero_ne_add_one 0 hsem

/-- Separation 3 (**Theorem 5**): `russellParamEqSeq` is unprovable in `GTNF`, despite being
cut-free provable in `GPCI` and `GPCI + nfTennantAxioms`. -/
theorem not_gtnf_proves_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GTNF memPred hmem) (russellParamEqSeq memPred hmem) := fun h ↦ by
  rcases gtnf_sub_gpci_nfTennantAxioms_valid h with ⟨d, hd⟩
  exact not_validNFTwoLL_russellParamEqSeq memPred hmem d hd

/-- Separation 3 (**Theorem 5**): `russellParamEqSeq` is also unprovable in `GTNF'`. -/
theorem not_gtnfPrime_proves_russellParamEqSeq (memPred : P) (hmem : ar memPred = 2) :
    ¬ Proves (GTNFPrime memPred hmem) (russellParamEqSeq memPred hmem) := fun h ↦
  not_gtnf_proves_russellParamEqSeq memPred hmem
    ((gtnf_iff_gtnfPrime (russellParamEqSeq memPred hmem)).mpr h)

/-! ### Drop-One Sharpness of `[Subsingleton P]` in `gtnf_adequacy_iff` -/

/-- Arity function on `Bool` with a unary foreign predicate `true` (`ar = 1`) and a binary
membership predicate `false` (`ar = 2`). -/
@[expose] def fpAr : Bool → ℕ := fun b ↦ if b then 1 else 2

private theorem validNFTwoLL_castAnt' {spec : CalcSpec P ar}
    {Γ₁ Γ₂ Δ : Multiset (TFOFormula P ar)} (h : Γ₁ = Γ₂)
    {d : TFODeriv spec ⟨Γ₁, Δ⟩} (hd : ValidNFTwoLL d) :
    ValidNFTwoLL (TFODeriv.castAnt h d) := by
  subst h; exact hd

/-- Over the non-subsingleton signature `(Bool, fpAr)`, `GPCI + nfTennantAxioms` proves
foreign-predicate congruence `a = b, P(a) ⇒ P(b)` with a `ValidNFTwoLL` derivation. -/
theorem gpci_valid_proves_foreign_pred_cong :
    ∃ d : TFODeriv
        (GPCI.withAxioms {s | nfTennantAxioms (P := Bool) (ar := fpAr) false rfl s})
        ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
         {.pred true (fun _ ↦ .param 1)}⟩,
      ValidNFTwoLL d := by
  let hcast : ({.pred true (fun _ ↦ .param 0), .eq (.param 0) (.param 1)} :
      Multiset (TFOFormula Bool fpAr)) =
      {.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)} :=
    Multiset.pair_comm _ _
  let d₁ : TFODeriv
      (GPCI.withAxioms {s | nfTennantAxioms (P := Bool) (ar := fpAr) false rfl s})
      ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
       {.eq (.param 0) (.param 1)}⟩ :=
    .ax (.eq (.param 0) (.param 1)) _ 0
  let d₂ : TFODeriv
      (GPCI.withAxioms {s | nfTennantAxioms (P := Bool) (ar := fpAr) false rfl s})
      ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
       {.pred true (fun _ ↦ .param 0)}⟩ :=
    TFODeriv.castAnt hcast (.ax (.pred true (fun _ ↦ .param 0)) _ 0)
  let d : TFODeriv
      (GPCI.withAxioms {s | nfTennantAxioms (P := Bool) (ar := fpAr) false rfl s})
      ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
       {.pred true (fun _ ↦ .param 1)}⟩ :=
    TFODeriv.twoLL (φ := .pred true (fun _ ↦ .bvar 0)) rfl 0 (.param 0) (.param 1)
      (locallyClosedTerm_param 0) (locallyClosedTerm_param 1)
      (isAtomic_pred true _) d₁ d₂
  refine ⟨d, ?_⟩
  have hv₁ : ValidNFTwoLL d₁ := trivial
  have hv₂ : ValidNFTwoLL d₂ := validNFTwoLL_castAnt' hcast trivial
  exact ⟨trivial, hv₁, hv₂⟩

mutual
  private def fpExtTerm (benv : ℕ → Bool) : TFOTerm Bool fpAr → Bool
    | .bvar x => benv x
    | .param _ => false
    | .tfo x φ => fpExtFormula (Function.update benv x false) φ

  private def fpExtFormula (benv : ℕ → Bool) : TFOFormula Bool fpAr → Bool
    | .pred p args =>
      if hp : p = false then
        fpExtTerm benv (args (Fin.cast (Eq.symm (hp ▸ (rfl : fpAr false = 2))) (1 : Fin 2)))
      else false
    | .eq t₁ t₂ => fpExtTerm benv t₁ == fpExtTerm benv t₂
    | .neg φ => !fpExtFormula benv φ
    | .and φ ψ => fpExtFormula benv φ && fpExtFormula benv ψ
    | .or φ ψ => fpExtFormula benv φ || fpExtFormula benv ψ
    | .imp φ ψ => !fpExtFormula benv φ || fpExtFormula benv ψ
    | .iff φ ψ => fpExtFormula benv φ == fpExtFormula benv ψ
    | .all x φ | .ex x φ => fpExtFormula (Function.update benv x false) φ
end

private def fpRawTerm (ρ benvR : ℕ → Bool) : TFOTerm Bool fpAr → Bool
  | .bvar x => benvR x
  | .param a => ρ a
  | .tfo _ _ => false

private def fpEvalFormula (ρ benvE benvR : ℕ → Bool) : TFOFormula Bool fpAr → Bool
  | .pred p args =>
    if hp : p = true then
      fpRawTerm ρ benvR (args (Fin.cast (Eq.symm (hp ▸ (rfl : fpAr true = 1))) (0 : Fin 1)))
    else
      fpExtTerm benvE (args (Fin.cast
        (Eq.symm ((Bool.eq_false_iff.mpr hp) ▸ (rfl : fpAr false = 2))) (1 : Fin 2)))
  | .eq t₁ t₂ => fpExtTerm benvE t₁ == fpExtTerm benvE t₂
  | .neg φ => !fpEvalFormula ρ benvE benvR φ
  | .and φ ψ => fpEvalFormula ρ benvE benvR φ && fpEvalFormula ρ benvE benvR ψ
  | .or φ ψ => fpEvalFormula ρ benvE benvR φ || fpEvalFormula ρ benvE benvR ψ
  | .imp φ ψ => !fpEvalFormula ρ benvE benvR φ || fpEvalFormula ρ benvE benvR ψ
  | .iff φ ψ => fpEvalFormula ρ benvE benvR φ == fpEvalFormula ρ benvE benvR ψ
  | .all x φ =>
    fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x true) φ &&
    fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x false) φ
  | .ex x φ =>
    fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x true) φ ||
    fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x false) φ

private theorem fpRawTerm_congr_param {ρ₁ ρ₂ benvR : ℕ → Bool} (t : TFOTerm Bool fpAr)
    (h : ∀ a ∈ paramsTerm t, ρ₁ a = ρ₂ a) :
    fpRawTerm ρ₁ benvR t = fpRawTerm ρ₂ benvR t := by
  cases t with
  | bvar _ => rfl
  | param a => exact h a (Finset.mem_singleton_self a)
  | tfo _ _ => rfl

private theorem fpEvalFormula_congr_param {ρ₁ ρ₂ benvE benvR : ℕ → Bool}
    (φ : TFOFormula Bool fpAr) (h : ∀ a ∈ paramsFormula φ, ρ₁ a = ρ₂ a) :
    fpEvalFormula ρ₁ benvE benvR φ = fpEvalFormula ρ₂ benvE benvR φ := by
  cases φ with
  | pred p args =>
    simp only [fpEvalFormula]
    split_ifs with hp
    · exact fpRawTerm_congr_param _ fun a ha ↦
        h a (by simp only [paramsFormula, mem_finUnion_iff]; exact ⟨_, ha⟩)
    · rfl
  | eq _ _ => rfl
  | neg ψ => simp [fpEvalFormula, fpEvalFormula_congr_param ψ h]
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
    simp [fpEvalFormula,
      fpEvalFormula_congr_param ψ₁ fun a ha ↦ h a (Finset.mem_union_left _ ha),
      fpEvalFormula_congr_param ψ₂ fun a ha ↦ h a (Finset.mem_union_right _ ha)]
  | all _ ψ | ex _ ψ =>
    simp [fpEvalFormula, fpEvalFormula_congr_param ψ h]

mutual
  private theorem fpExtTerm_congr {benv₁ benv₂ : ℕ → Bool} (t : TFOTerm Bool fpAr)
      (h : ∀ x ∈ freeBVarsTerm t, benv₁ x = benv₂ x) :
      fpExtTerm benv₁ t = fpExtTerm benv₂ t := by
    cases t with
    | bvar x => exact h x (Finset.mem_singleton_self x)
    | param _ => rfl
    | tfo x φ =>
      refine fpExtFormula_congr φ fun y hy ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Function.update_of_ne hyx]
        exact h y (by simp [freeBVarsTerm, hy, hyx])

  private theorem fpExtFormula_congr {benv₁ benv₂ : ℕ → Bool} (φ : TFOFormula Bool fpAr)
      (h : ∀ x ∈ freeBVarsFormula φ, benv₁ x = benv₂ x) :
      fpExtFormula benv₁ φ = fpExtFormula benv₂ φ := by
    cases φ with
    | pred p args =>
      simp only [fpExtFormula]
      split_ifs with hp
      · exact fpExtTerm_congr _ fun x hx ↦
          h x (by simp only [freeBVarsFormula, mem_finUnion_iff]; exact ⟨_, hx⟩)
      · rfl
    | eq t₁ t₂ =>
      simp only [fpExtFormula,
        fpExtTerm_congr t₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        fpExtTerm_congr t₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
    | neg ψ => simp [fpExtFormula, fpExtFormula_congr ψ h]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [fpExtFormula,
        fpExtFormula_congr ψ₁ (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
        fpExtFormula_congr ψ₂ (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
    | all x ψ | ex x ψ =>
      refine fpExtFormula_congr ψ fun y hy ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Function.update_of_ne hyx]
        exact h y (by simp [freeBVarsFormula, hy, hyx])
end

mutual
  private theorem fpExtTerm_instBVar_lc (benv : ℕ → Bool) (x : ℕ) {t : TFOTerm Bool fpAr}
      (ht : LocallyClosedTerm t) (s : TFOTerm Bool fpAr) :
      fpExtTerm benv (instBVarTerm x t s) =
        fpExtTerm (Function.update benv x (fpExtTerm benv t)) s := by
    cases s with
    | bvar y =>
      by_cases hyx : y = x
      · subst hyx; simp [instBVarTerm, fpExtTerm]
      · simp [instBVarTerm, hyx, fpExtTerm]
    | param _ => rfl
    | tfo y ψ =>
      by_cases hyx : y = x
      · subst hyx
        simp [instBVarTerm, fpExtTerm, Function.update_idem]
      · simp only [instBVarTerm, hyx, ↓reduceIte, fpExtTerm]
        rw [fpExtFormula_instBVar_lc _ x ht ψ, Function.update_comm (Ne.symm hyx)]
        have hval : fpExtTerm (Function.update benv y false) t = fpExtTerm benv t :=
          fpExtTerm_congr t fun w hw ↦ by
            have : w ∈ (∅ : Finset ℕ) := ht ▸ hw; exact False.elim (Finset.notMem_empty _ this)
        rw [hval]

  private theorem fpExtFormula_instBVar_lc (benv : ℕ → Bool) (x : ℕ) {t : TFOTerm Bool fpAr}
      (ht : LocallyClosedTerm t) (φ : TFOFormula Bool fpAr) :
      fpExtFormula benv (instBVarFormula x t φ) =
        fpExtFormula (Function.update benv x (fpExtTerm benv t)) φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, fpExtFormula]
      split_ifs with hp
      · exact fpExtTerm_instBVar_lc benv x ht _
      · rfl
    | eq s₁ s₂ =>
      simp [instBVarFormula, fpExtFormula,
        fpExtTerm_instBVar_lc benv x ht s₁, fpExtTerm_instBVar_lc benv x ht s₂]
    | neg ψ => simp [instBVarFormula, fpExtFormula, fpExtFormula_instBVar_lc benv x ht ψ]
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      simp [instBVarFormula, fpExtFormula,
        fpExtFormula_instBVar_lc benv x ht ψ₁, fpExtFormula_instBVar_lc benv x ht ψ₂]
    | all y ψ | ex y ψ =>
      by_cases hyx : y = x
      · subst hyx; simp [instBVarFormula, fpExtFormula, Function.update_idem]
      · simp only [instBVarFormula, hyx, ↓reduceIte, fpExtFormula]
        rw [fpExtFormula_instBVar_lc _ x ht ψ, Function.update_comm (Ne.symm hyx)]
        have hval : fpExtTerm (Function.update benv y false) t = fpExtTerm benv t :=
          fpExtTerm_congr t fun w hw ↦ by
            have : w ∈ (∅ : Finset ℕ) := ht ▸ hw; exact False.elim (Finset.notMem_empty _ this)
        rw [hval]
end

private theorem fpRawTerm_instBVar_param (ρ benvR : ℕ → Bool) (x a : ℕ)
    (s : TFOTerm Bool fpAr) :
    fpRawTerm ρ benvR (instBVarTerm x (.param a) s) =
      fpRawTerm ρ (Function.update benvR x (ρ a)) s := by
  cases s with
  | bvar y =>
    by_cases hyx : y = x
    · subst hyx; simp [instBVarTerm, fpRawTerm]
    · simp [instBVarTerm, hyx, fpRawTerm]
  | param _ => rfl
  | tfo y ψ =>
    by_cases hyx : y = x <;> simp [instBVarTerm, hyx, fpRawTerm]

private theorem fpEvalFormula_instBVar_param (ρ benvE benvR : ℕ → Bool) (x a : ℕ)
    (φ : TFOFormula Bool fpAr) :
    fpEvalFormula ρ benvE benvR (instBVarFormula x (.param a) φ) =
      fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x (ρ a)) φ := by
  cases φ with
  | pred p args =>
    simp only [instBVarFormula, fpEvalFormula]
    split_ifs with hp
    · exact fpRawTerm_instBVar_param ρ benvR x a _
    · exact fpExtTerm_instBVar_lc benvE x (locallyClosedTerm_param a) _
  | eq s₁ s₂ =>
    simp [instBVarFormula, fpEvalFormula, fpExtTerm,
      fpExtTerm_instBVar_lc benvE x (locallyClosedTerm_param a) s₁,
      fpExtTerm_instBVar_lc benvE x (locallyClosedTerm_param a) s₂]
  | neg ψ =>
    simp [instBVarFormula, fpEvalFormula, fpEvalFormula_instBVar_param ρ benvE benvR x a ψ]
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
    simp [instBVarFormula, fpEvalFormula,
      fpEvalFormula_instBVar_param ρ benvE benvR x a ψ₁,
      fpEvalFormula_instBVar_param ρ benvE benvR x a ψ₂]
  | all y ψ | ex y ψ =>
    by_cases hyx : y = x
    · subst hyx; simp [instBVarFormula, fpEvalFormula, Function.update_idem]
    · simp only [instBVarFormula, hyx, ↓reduceIte, fpEvalFormula]
      rw [fpEvalFormula_instBVar_param ρ _ _ x a ψ,
        fpEvalFormula_instBVar_param ρ _ _ x a ψ,
        Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx),
        Function.update_comm (Ne.symm hyx)]

private theorem fpEvalFormula_instBVar_lc_false (ρ benvE benvR : ℕ → Bool) (x : ℕ)
    {t : TFOTerm Bool fpAr} (ht : LocallyClosedTerm t)
    (args : Fin (fpAr false) → TFOTerm Bool fpAr) :
    fpEvalFormula ρ benvE benvR (instBVarFormula x t (.pred false args)) =
      fpEvalFormula ρ (Function.update benvE x (fpExtTerm benvE t)) benvR (.pred false args) := by
  simp only [instBVarFormula, fpEvalFormula, Bool.false_eq_true, ↓reduceDIte]
  exact fpExtTerm_instBVar_lc benvE x ht _

private theorem fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt
    (ρ benvE benvR : ℕ → Bool) {bvarLvl paramLvl : ℕ → ℤ} {φ : TFOFormula Bool fpAr}
    (h : IsStratifiedAt (P := Bool) (ar := fpAr) false rfl bvarLvl paramLvl φ) :
    fpEvalFormula ρ benvE benvR φ = fpExtFormula benvE φ := by
  cases φ with
  | pred p args =>
    rcases h with ⟨rfl, _⟩
    rfl
  | eq _ _ => rfl
  | neg ψ =>
    have ih := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt ρ benvE benvR (φ := ψ) h
    simp [fpEvalFormula, fpExtFormula, ih]
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
    have ih₁ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt ρ benvE benvR (φ := ψ₁) h.1
    have ih₂ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt ρ benvE benvR (φ := ψ₂) h.2
    simp [fpEvalFormula, fpExtFormula, ih₁, ih₂]
  | all x ψ =>
    rcases h with ⟨_, hl⟩
    have ih₁ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt
      ρ (Function.update benvE x false) (Function.update benvR x true) (φ := ψ) hl
    have ih₂ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt
      ρ (Function.update benvE x false) (Function.update benvR x false) (φ := ψ) hl
    simp only [fpEvalFormula, fpExtFormula, ih₁, ih₂, Bool.and_self]
  | ex x ψ =>
    rcases h with ⟨_, hl⟩
    have ih₁ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt
      ρ (Function.update benvE x false) (Function.update benvR x true) (φ := ψ) hl
    have ih₂ := fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt
      ρ (Function.update benvE x false) (Function.update benvR x false) (φ := ψ) hl
    simp only [fpEvalFormula, fpExtFormula, ih₁, ih₂, Bool.or_self]

private theorem fpEvalFormula_eq_fpExtFormula_of_isStratified
    (ρ benvE benvR : ℕ → Bool) {φ : TFOFormula Bool fpAr}
    (h : IsStratified (P := Bool) (ar := fpAr) false rfl φ) :
    fpEvalFormula ρ benvE benvR φ = fpExtFormula benvE φ := by
  rcases h with ⟨bvarLvl, paramLvl, hat⟩
  exact fpEvalFormula_eq_fpExtFormula_of_isStratifiedAt ρ benvE benvR hat

private theorem fpEval_sound {s : Sequent Bool fpAr}
    (d : TFODeriv (GTNF (P := Bool) (ar := fpAr) false rfl) s) :
    ∀ ρ benvE benvR : ℕ → Bool,
      (∀ ψ ∈ s.ant, fpEvalFormula ρ benvE benvR ψ = true) →
        ∃ ψ ∈ s.suc, fpEvalFormula ρ benvE benvR ψ = true := by
  induction d with
  | ax φ _ _ =>
    exact fun _ _ _ hΓ ↦ ⟨φ, Multiset.mem_cons_self _ _, hΓ φ (Multiset.mem_cons_self _ _)⟩
  | extraAx hs => cases hs
  | cut _ _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_add.mpr (Or.inl hψ))) with
      ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · rcases ih₂ ρ benvE benvR (fun χ hχ ↦ by
        rcases Multiset.mem_cons.mp hχ with rfl | hΓ'
        · exact hv
        · exact hΓ χ (Multiset.mem_add.mpr (Or.inr hΓ'))) with ⟨χ, hχ, hχv⟩
      exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχ), hχv⟩
    · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hΔ), hv⟩
  | weakL _ _ ih =>
    exact fun ρ benvE benvR hΓ ↦ ih ρ benvE benvR fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)
  | weakR _ _ ih =>
    intro ρ benvE benvR hΓ; rcases ih ρ benvE benvR hΓ with ⟨ψ, hψ, hv⟩
    exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | contrL _ _ ih =>
    exact fun ρ benvE benvR hΓ ↦ ih ρ benvE benvR fun ψ hψ ↦ by
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · exact hΓ ψ h'
  | contrR _ _ ih =>
    intro ρ benvE benvR hΓ; rcases ih ρ benvE benvR hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact ⟨_, Multiset.mem_cons_self _ _, hv⟩
    · exact ⟨ψ, h', hv⟩
  | negL _ ih =>
    intro ρ benvE benvR hΓ
    have hneg := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, Bool.not_eq_true'] at hneg
    rcases ih ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | hΔ
    · exact absurd hv (by simp [hneg])
    · exact ⟨ψ, hΔ, hv⟩
  | @negR φ _ _ _ ih =>
    intro ρ benvE benvR hΓ
    by_cases hφ : fpEvalFormula ρ benvE benvR φ = true
    · rcases ih ρ benvE benvR (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact hφ
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · simp only [Bool.not_eq_true] at hφ
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, hφ]⟩
  | andL _ ih =>
    intro ρ benvE benvR hΓ
    have hand := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, Bool.and_eq_true] at hand
    refine ih ρ benvE benvR fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · exact hand.1
    · rcases Multiset.mem_cons.mp h' with rfl | h''
      · exact hand.2
      · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
  | andR _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    rcases ih₁ ρ benvE benvR hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | h₁
    · rcases ih₂ ρ benvE benvR hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, hv₁, hv₂]⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem h₂, hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem h₁, hv₁⟩
  | orL _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    have hor := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, Bool.or_eq_true] at hor
    rcases hor with h₁ | h₂
    · exact ih₁ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · exact ih₂ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | orR _ ih =>
    intro ρ benvE benvR hΓ; rcases ih ρ benvE benvR hΓ with ⟨ψ, hψ, hv⟩
    rcases Multiset.mem_cons.mp hψ with rfl | h₁
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, hv]⟩
    · rcases Multiset.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h₂, hv⟩
  | impL _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    have himp := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with h₁ | h₂
    · rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with
        ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · exact ⟨ψ, h', hv⟩
    · exact ih₂ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₂
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @impR φ _ _ _ _ ih =>
    intro ρ benvE benvR hΓ
    by_cases h₁ : fpEvalFormula ρ benvE benvR φ = true
    · rcases ih ρ benvE benvR (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · simp only [Bool.not_eq_true] at h₁
      exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, h₁]⟩
  | @iffL φ _ _ _ _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    have hiff := hΓ _ (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, beq_iff_eq] at hiff
    by_cases h₁ : fpEvalFormula ρ benvE benvR φ = true
    · have h₂ : fpEvalFormula ρ benvE benvR _ = true := hiff ▸ h₁
      exact ih₂ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · rcases Multiset.mem_cons.mp h' with rfl | h''
          · exact h₂
          · exact hΓ ψ (Multiset.mem_cons_of_mem h'')
    · simp only [Bool.not_eq_true] at h₁
      have h₂ : fpEvalFormula ρ benvE benvR _ = false := hiff ▸ h₁
      rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with
        ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact absurd hv (by simp [h₁])
      · rcases Multiset.mem_cons.mp h' with rfl | h''
        · exact absurd hv (by simp [h₂])
        · exact ⟨ψ, h'', hv⟩
  | @iffR φ ψ₀ _ _ _ _ ih₁ ih₂ =>
    intro ρ benvE benvR hΓ
    by_cases h₁ : fpEvalFormula ρ benvE benvR φ = true
    · rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact h₁
        · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, h₁, hv]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
    · by_cases h₂ : fpEvalFormula ρ benvE benvR ψ₀ = true
      · rcases ih₂ ρ benvE benvR (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · exact h₂
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, h₂, hv]⟩
        · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
      · simp only [Bool.not_eq_true] at h₁ h₂
        exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, h₁, h₂]⟩
  | @allL _ x t _ hp φ _ _ _ ih =>
    intro ρ benvE benvR hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      have hall := hΓ (.all x φ) (Multiset.mem_cons_self _ _)
      simp only [fpEvalFormula, Bool.and_eq_true] at hall
      refine ih ρ benvE benvR fun ψ hψ ↦ ?_
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [fpEvalFormula_instBVar_param]
        cases ρ a <;> simp [hall.1, hall.2]
      · exact hΓ ψ (Multiset.mem_cons_of_mem h')
  | @allR _ x a φ Γ Δ hfresh _ ih =>
    intro ρ benvE benvR hΓ
    simp only [Finset.mem_union, not_or] at hfresh
    have hbranch : ∀ b : Bool,
        fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x b) φ = true ∨
          ∃ ψ ∈ Δ, fpEvalFormula ρ benvE benvR ψ = true := by
      intro b
      let ρ' := Function.update ρ a b
      have hΓ' : ∀ ψ ∈ Γ, fpEvalFormula ρ' benvE benvR ψ = true := fun ψ hψ ↦ by
        rw [fpEvalFormula_congr_param (ρ₂ := ρ) ψ fun p hp ↦ by
          dsimp only [ρ']
          rw [Function.update_of_ne]
          intro h
          exact hfresh.1.1 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hp⟩)]
        exact hΓ ψ hψ
      rcases ih ρ' benvE benvR hΓ' with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · left
        rw [fpEvalFormula_instBVar_param] at hv
        simp only [ρ', Function.update_self] at hv
        rw [fpEvalFormula_congr_param (ρ₂ := ρ) φ fun p hp ↦ by
          rw [Function.update_of_ne]
          intro h
          exact hfresh.2 (h ▸ hp)] at hv
        exact hv
      · right
        refine ⟨ψ, hΔ, ?_⟩
        rw [fpEvalFormula_congr_param (ρ₂ := ρ) ψ fun p hp ↦ by
          dsimp only [ρ']
          rw [Function.update_of_ne]
          intro h
          exact hfresh.1.2 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hΔ, hp⟩)] at hv
        exact hv
    rcases hbranch true with ht | ⟨ψ, hψ, hv⟩
    · rcases hbranch false with hf | ⟨ψ, hψ, hv⟩
      · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, ht, hf]⟩
      · exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
    · exact ⟨ψ, Multiset.mem_cons_of_mem hψ, hv⟩
  | @exL _ x a φ Γ Δ hfresh _ ih =>
    intro ρ benvE benvR hΓ
    simp only [Finset.mem_union, not_or] at hfresh
    have hex := hΓ (.ex x φ) (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, Bool.or_eq_true] at hex
    have hstep : ∀ b : Bool,
        fpEvalFormula ρ (Function.update benvE x false) (Function.update benvR x b) φ = true →
          ∃ ψ ∈ Δ, fpEvalFormula ρ benvE benvR ψ = true := by
      intro b hb
      let ρ' := Function.update ρ a b
      have hΓ' : ∀ ψ ∈ instBVarFormula x (.param a) φ ::ₘ Γ,
          fpEvalFormula ρ' benvE benvR ψ = true := fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | hG
        · rw [fpEvalFormula_instBVar_param]
          simp only [ρ', Function.update_self]
          rw [fpEvalFormula_congr_param (ρ₂ := ρ) φ fun p hp ↦ by
            rw [Function.update_of_ne]
            intro h
            exact hfresh.2 (h ▸ hp)]
          exact hb
        · rw [fpEvalFormula_congr_param (ρ₂ := ρ) ψ fun p hp ↦ by
            dsimp only [ρ']
            rw [Function.update_of_ne]
            intro h
            exact hfresh.1.1 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hG, hp⟩)]
          exact hΓ ψ (Multiset.mem_cons_of_mem hG)
      rcases ih ρ' benvE benvR hΓ' with ⟨ψ, hψ, hv⟩
      refine ⟨ψ, hψ, ?_⟩
      rw [fpEvalFormula_congr_param (ρ₂ := ρ) ψ fun p hp ↦ by
        dsimp only [ρ']
        rw [Function.update_of_ne]
        intro h
        exact hfresh.1.2 (h ▸ mem_paramsMultiset_iff.mpr ⟨ψ, hψ, hp⟩)] at hv
      exact hv
    rcases hex with ht | hf
    · exact hstep true ht
    · exact hstep false hf
  | @exR _ x t _ hp φ _ _ _ ih =>
    intro ρ benvE benvR hΓ
    cases t with
    | bvar _ | tfo _ _ => cases hp rfl
    | param a =>
      rcases ih ρ benvE benvR hΓ with ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | h'
      · rw [fpEvalFormula_instBVar_param] at hv
        refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
        simp only [fpEvalFormula, Bool.or_eq_true]
        cases hρ : ρ a
        · right; rwa [hρ] at hv
        · left; rwa [hρ] at hv
      · exact ⟨ψ, Multiset.mem_cons_of_mem h', hv⟩
  | ref _ t _ _ ih =>
    intro ρ benvE benvR hΓ
    refine ih ρ benvE benvR fun ψ hψ ↦ ?_
    rcases Multiset.mem_cons.mp hψ with rfl | h'
    · simp [fpEvalFormula]
    · exact hΓ ψ h'
  | @nfTennantR _ _ hn _ x a t _ φ _ hstrat _ _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro ρ benvE benvR hΓ
    by_cases heq : fpExtTerm benvE t = fpExtTerm benvE (.tfo x φ)
    · exact ⟨_, Multiset.mem_cons_self _ _, by simp [fpEvalFormula, heq]⟩
    · have hinst : fpEvalFormula ρ benvE benvR (instBVarFormula x (.param a) φ) =
          fpExtTerm benvE (.tfo x φ) := by
        rw [fpEvalFormula_instBVar_param,
          fpEvalFormula_eq_fpExtFormula_of_isStratified _ _ _ hstrat]
        rfl
      have hmemP : fpEvalFormula ρ benvE benvR
          (.pred false fun i ↦ if i.val = 0 then .param a else t) =
          fpExtTerm benvE t := by
        simp [fpEvalFormula]
      cases hval : fpExtTerm benvE (.tfo x φ) with
      | true =>
        have htval : fpExtTerm benvE t = false := by
          cases htv : fpExtTerm benvE t <;> simp_all
        rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · rw [hinst, hval]
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | hΔ
        · rw [hmemP, htval] at hv; cases hv
        · exact ⟨ψ, Multiset.mem_cons_of_mem hΔ, hv⟩
      | false =>
        have htval : fpExtTerm benvE t = true := by
          cases htv : fpExtTerm benvE t <;> simp_all
        rcases ih₂ ρ benvE benvR (fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · rw [hmemP, htval]
          · exact hΓ ψ h') with ⟨ψ, hψ, hv⟩
        rcases Multiset.mem_cons.mp hψ with rfl | hΔ
        · rw [hinst, hval] at hv; cases hv
        · exact ⟨ψ, Multiset.mem_cons_of_mem hΔ, hv⟩
  | @nfTennantL1 _ _ hn _ x b t _ φ _ hstrat _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro ρ benvE benvR hΓ
    have heq := hΓ (.eq t (.tfo x φ)) (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, beq_iff_eq] at heq
    have hinst : fpEvalFormula ρ benvE benvR (instBVarFormula x (.param b) φ) =
        fpExtTerm benvE (.tfo x φ) := by
      rw [fpEvalFormula_instBVar_param,
        fpEvalFormula_eq_fpExtFormula_of_isStratified _ _ _ hstrat]
      rfl
    have hmemP : fpEvalFormula ρ benvE benvR
        (.pred false fun i ↦ if i.val = 0 then .param b else t) =
        fpExtTerm benvE t := by
      simp [fpEvalFormula]
    by_cases htval : fpExtTerm benvE t = true
    · exact ih₂ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · rw [hmemP, htval]
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · simp only [Bool.not_eq_true] at htval
      rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with
        ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · rw [hinst, ← heq, htval] at hv; cases hv
      · exact ⟨ψ, hΔ, hv⟩
  | @nfTennantL2 _ _ hn _ x b t _ φ _ hstrat _ _ _ _ ih₁ ih₂ =>
    cases hn
    intro ρ benvE benvR hΓ
    have heq := hΓ (.eq t (.tfo x φ)) (Multiset.mem_cons_self _ _)
    simp only [fpEvalFormula, beq_iff_eq] at heq
    have hinst : fpEvalFormula ρ benvE benvR (instBVarFormula x (.param b) φ) =
        fpExtTerm benvE (.tfo x φ) := by
      rw [fpEvalFormula_instBVar_param,
        fpEvalFormula_eq_fpExtFormula_of_isStratified _ _ _ hstrat]
      rfl
    have hmemP : fpEvalFormula ρ benvE benvR
        (.pred false fun i ↦ if i.val = 0 then .param b else t) =
        fpExtTerm benvE t := by
      simp [fpEvalFormula]
    by_cases htval : fpExtTerm benvE t = true
    · exact ih₂ ρ benvE benvR fun ψ hψ ↦ by
        rcases Multiset.mem_cons.mp hψ with rfl | h'
        · rw [hinst, ← heq, htval]
        · exact hΓ ψ (Multiset.mem_cons_of_mem h')
    · simp only [Bool.not_eq_true] at htval
      rcases ih₁ ρ benvE benvR (fun ψ hψ ↦ hΓ ψ (Multiset.mem_cons_of_mem hψ)) with
        ⟨ψ, hψ, hv⟩
      rcases Multiset.mem_cons.mp hψ with rfl | hΔ
      · rw [hmemP, htval] at hv; cases hv
      · exact ⟨ψ, hΔ, hv⟩
  | twoLLPrime hn _ x t t' ht ht' args _ _ ih₁ ih₂ =>
    cases hn
    intro ρ benvE benvR hΓ
    rcases ih₁ ρ benvE benvR hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ
    · rcases ih₂ ρ benvE benvR hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ'
      · simp only [fpEvalFormula, beq_iff_eq] at hv₁
        rw [fpEvalFormula_instBVar_lc_false ρ benvE benvR x ht, hv₁,
          ← fpEvalFormula_instBVar_lc_false ρ benvE benvR x ht'] at hv₂
        exact ⟨_, Multiset.mem_cons_self _ _, hv₂⟩
      · exact ⟨ψ₂, Multiset.mem_cons_of_mem hΔ', hv₂⟩
    · exact ⟨ψ₁, Multiset.mem_cons_of_mem hΔ, hv₁⟩
  | threeLLPrime _ t t' t'' _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro ρ benvE benvR hΓ
    rcases ih₁ ρ benvE benvR hΓ with ⟨ψ₁, hψ₁, hv₁⟩
    rcases Multiset.mem_cons.mp hψ₁ with rfl | hΔ₁
    · rcases ih₂ ρ benvE benvR hΓ with ⟨ψ₂, hψ₂, hv₂⟩
      rcases Multiset.mem_cons.mp hψ₂ with rfl | hΔ₂
      · simp only [fpEvalFormula, beq_iff_eq] at hv₁ hv₂
        exact ih₃ ρ benvE benvR fun ψ hψ ↦ by
          rcases Multiset.mem_cons.mp hψ with rfl | h'
          · simp [fpEvalFormula, ← hv₁, hv₂]
          · exact hΓ ψ h'
      · exact ⟨ψ₂, hΔ₂, hv₂⟩
    · exact ⟨ψ₁, hΔ₁, hv₁⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | twoLL h
  | twoLLRestricted h | oneLL h
  | ext h | av h | extAV h | witnessParam h | tennantFreeR h | tennantFreeE1 h
  | tennantFreeE2 h | tennantFreeE3 h | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h | trRule h | eRule h
  | threeLLPrimeRestricted h => cases h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLDoublePrime _ h => cases h

/-- Drop-one sharpness of `[Subsingleton P]` in `gtnf_adequacy_iff`: over `(Bool, fpAr)`,
`a = b, P(a) ⇒ P(b)` is unprovable in `GTNF`, despite having a `ValidNFTwoLL` proof in
`GPCI + nfTennantAxioms` (`gpci_valid_proves_foreign_pred_cong`). -/
theorem not_gtnf_proves_foreign_pred_cong :
    ¬ Proves (GTNF (P := Bool) (ar := fpAr) false rfl)
        ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
         {.pred true (fun _ ↦ .param 1)}⟩ := by
  rintro ⟨d⟩
  have hΓ : ∀ ψ ∈ ({.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)} :
      Multiset (TFOFormula Bool fpAr)),
      fpEvalFormula (fun a ↦ a == 0) (fun _ ↦ false) (fun _ ↦ false) ψ = true := by
    intro ψ hψ
    rcases Multiset.mem_cons.mp hψ with rfl | hψ'
    · rfl
    · rw [Multiset.mem_singleton] at hψ'; subst hψ'; rfl
  rcases fpEval_sound d (fun a ↦ a == 0) (fun _ ↦ false) (fun _ ↦ false) hΓ with
    ⟨ψ, hψ, hv⟩
  rw [Multiset.mem_singleton] at hψ; subst hψ; cases hv

/-- Drop-one sharpness of `[Subsingleton P]`: `a = b, P(a) ⇒ P(b)` is also unprovable in
`GTNF'`. -/
theorem not_gtnfPrime_proves_foreign_pred_cong :
    ¬ Proves (GTNFPrime (P := Bool) (ar := fpAr) false rfl)
        ⟨{.eq (.param 0) (.param 1), .pred true (fun _ ↦ .param 0)},
         {.pred true (fun _ ↦ .param 1)}⟩ := fun h ↦
  not_gtnf_proves_foreign_pred_cong (gtnf_iff_gtnfPrime _ |>.mpr h)

end NFTIdentitySeparation

end Papers.arxiv_2412_01414
