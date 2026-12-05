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
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h | oneLL h | ext h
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

end NFTIdentitySeparation

end Papers.arxiv_2412_01414
