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
public import Papers.arxiv_2412_01414.NFTRussellInvariance

/-!
# Permutation Symmetry and NF Tennant Axiom Soundness in `s3Eval`

Establishes permutation symmetry of the Russell-parameter non-congruence model (`Theorem 5`,
`main.tex`, line 1107, `arXiv:2412.01414`), proves that no
stratified set abstract coincides with the common parity extension `{e | parClass e % 2 = 0}` of
unstratified abstracts, and validates all `nfTennantAxioms` in `s3Eval`.

## Main declarations

- `s3Eval_tfo_ne_even`: no stratified set abstract evaluated in `s3EvalTerm` has extension
  `{e | parClass e % 2 = 0}`.
- `s3EvalFormula_nfTennantAxioms`: every axiom sequent in `nfTennantAxioms` is true in
  `s3EvalFormula` under any `s3ExtClosed` variable assignment.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTRussellSymmetry

variable {P : Type u} {ar : P → ℕ}

private def permVal (π : Equiv.Perm ℕ) : Val P ar → Val P ar
  | .par d => .par (π d)
  | .strat S => .strat {d | π.symm d ∈ S}
  | .unstrat y χ => .unstrat y χ

private theorem parClass_idem (d : ℕ) : parClass (parClass d) = parClass d := by
  by_cases h0 : d = 0
  · subst h0; simp [parClass_zero]
  · by_cases h1 : d = 1
    · subst h1; simp [parClass_one, parClass_zero]
    · simp [parClass_of_gt_one (by omega : 1 < d)]

private theorem parClass_perm {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1) (d : ℕ) :
    parClass (π d) = π (parClass d) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [parClass_zero, h0]
  · by_cases hd1 : d = 1
    · subst hd1; simp [parClass_one, h0, h1]
    · have hp0 : π d ≠ 0 := fun h ↦ hd0 (π.injective (h.trans h0.symm))
      have hp1 : π d ≠ 1 := fun h ↦ hd1 (π.injective (h.trans h1.symm))
      rw [parClass_of_gt_one (by omega), parClass_of_gt_one (by omega)]

private theorem permVal_isUnstrat (π : Equiv.Perm ℕ) (u : Val P ar) :
    IsUnstrat (permVal π u) ↔ IsUnstrat u := by
  cases u with
  | par _ => simp [permVal, isUnstrat_par]
  | strat _ => simp [permVal, isUnstrat_strat]
  | unstrat _ _ => simp [permVal, isUnstrat_unstrat]

private theorem permVal_extOf {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1)
    {u : Val P ar} (hu : ¬ IsUnstrat u) (e : ℕ) :
    e ∈ extOf (permVal π u) ↔ π.symm e ∈ extOf u := by
  have h0' : π.symm 0 = 0 := π.symm_apply_eq.mpr h0.symm
  have h1' : π.symm 1 = 1 := π.symm_apply_eq.mpr h1.symm
  cases u with
  | par d =>
    simp only [permVal, extOf_par, Set.mem_ofPred_eq, parClass_perm h0 h1 d,
      parClass_perm h0' h1' e]
    exact ⟨fun h ↦ π.symm_apply_eq.mpr h, fun h ↦ π.symm_apply_eq.mp h⟩
  | strat _ => simp only [permVal, extOf_strat, Set.mem_ofPred_eq]
  | unstrat _ _ => exact False.elim (hu (isUnstrat_unstrat _ _))

private theorem permVal_eqVal {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1)
    {u v : Val P ar} (hu : ¬ IsUnstrat u) (hv : ¬ IsUnstrat v) :
    eqVal (permVal π u) (permVal π v) ↔ eqVal u v := by
  have hpu : ¬ IsUnstrat (permVal π u) := (permVal_isUnstrat π u).not.mpr hu
  have hpv : ¬ IsUnstrat (permVal π v) := (permVal_isUnstrat π v).not.mpr hv
  rw [eqVal_def, eqVal_def, toClass_eq_inl_extOf hpu, toClass_eq_inl_extOf hpv,
    toClass_eq_inl_extOf hu, toClass_eq_inl_extOf hv, Sum.inl.injEq, Sum.inl.injEq,
    Set.ext_iff, Set.ext_iff]
  simp only [permVal_extOf h0 h1 hu, permVal_extOf h0 h1 hv]
  exact ⟨fun h x ↦ by simpa using h (π x), fun h x ↦ h (π.symm x)⟩

private theorem permVal_memVal {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1)
    {u v : Val P ar} (hu : ¬ IsUnstrat u) (hv : ¬ IsUnstrat v) :
    memVal (permVal π u) (permVal π v) ↔ memVal u v := by
  have hpu : ¬ IsUnstrat (permVal π u) := (permVal_isUnstrat π u).not.mpr hu
  have hcu : toClass u = Sum.inl (extOf u) := toClass_eq_inl_extOf hu
  have hpu_cls : toClass (permVal π u) = Sum.inl (extOf (permVal π u)) :=
    toClass_eq_inl_extOf hpu
  have h0' : π.symm 0 = 0 := π.symm_apply_eq.mpr h0.symm
  have h1' : π.symm 1 = 1 := π.symm_apply_eq.mpr h1.symm
  rw [memVal_def, memVal_def]
  constructor
  · rintro ⟨c, hc, hmem⟩
    refine ⟨π.symm c, ?_, (permVal_extOf h0 h1 hv c).mp hmem⟩
    rw [hcu, Sum.inl.injEq]
    ext x
    rw [← Equiv.symm_apply_apply π x, ← permVal_extOf h0 h1 hu (π x)]
    rw [hpu_cls, Sum.inl.injEq] at hc
    rw [hc, Set.mem_ofPred_eq, Set.mem_ofPred_eq, parClass_perm h0 h1 x, Equiv.symm_apply_apply]
    exact ⟨fun h ↦ π.eq_symm_apply.mpr h, fun h ↦ π.eq_symm_apply.mp h⟩
  · rintro ⟨c, hc, hmem⟩
    refine ⟨π c, ?_, (permVal_extOf h0 h1 hv (π c)).mpr (by simpa using hmem)⟩
    rw [hpu_cls, Sum.inl.injEq]
    ext x
    rw [permVal_extOf h0 h1 hu x, hcu, Sum.inl.injEq] at *
    rw [hc, Set.mem_ofPred_eq, Set.mem_ofPred_eq, parClass_perm h0' h1' x]
    exact ⟨fun h ↦ π.symm_apply_eq.mp h, fun h ↦ π.symm_apply_eq.mpr h⟩

mutual
  private theorem s3EvalTerm_permVal (memPred : P) (hmem : ar memPred = 2)
      {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1)
      {ρ : ℕ → ℕ} {bound : Finset ℕ} {bL : ℕ → ℤ} {env : ℕ → Val P ar}
      (s : TFOTerm P ar) {l : ℤ}
      (hp : ∀ a ∈ paramsTerm s, π (ρ a) = ρ a)
      (hs : IsBoundStratifiedTermAt memPred hmem bound bL s l)
      (hnu : ∀ z ∈ freeBVarsTerm s, ¬ IsUnstrat (env z)) :
      s3EvalTerm memPred hmem ρ (permVal π ∘ env) s =
        permVal π (s3EvalTerm memPred hmem ρ env s) := by
    cases s with
    | bvar _ => rw [s3EvalTerm_bvar, s3EvalTerm_bvar]; rfl
    | param a =>
      rw [s3EvalTerm_param, s3EvalTerm_param, permVal, hp a (Finset.mem_singleton_self a)]
    | tfo w ψ =>
      rw [isBoundStratifiedTermAt_tfo] at hs
      have hb : IsStratTfoBody memPred hmem w ψ := isStratTfoBody_of_bound hs
      have hnu' : ∀ z ∈ freeBVarsTerm (.tfo w ψ), ¬ IsUnstrat ((permVal π ∘ env) z) :=
        fun z hz ↦ (permVal_isUnstrat π (env z)).not.mpr (hnu z hz)
      rw [s3EvalTerm_tfo_def, s3EvalTerm_tfo_def]
      split_ifs with h₁ h₂ h₂
      · simp only [permVal, Val.strat.injEq]
        ext d
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        have hu : Function.update (permVal π ∘ env) w (.par d) =
            permVal π ∘ Function.update env w (.par (π.symm d)) := by
          ext z; by_cases hzw : z = w <;> simp [Function.update, hzw, permVal]
        rw [hu]
        exact s3EvalFormula_permVal memPred hmem h0 h1 ψ hp
          ((isStratTfoBody_iff memPred hmem w ψ).mp hb) fun z hz ↦ by
            by_cases hzw : z = w
            · subst hzw; simp [isUnstrat_par]
            · rw [Function.update_of_ne hzw]
              exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)
      · exact False.elim (h₂ ⟨hb, hnu⟩)
      · exact False.elim (h₁ ⟨hb, hnu'⟩)
      · exact False.elim (h₁ ⟨hb, hnu'⟩)

  private theorem s3EvalFormula_permVal (memPred : P) (hmem : ar memPred = 2)
      {π : Equiv.Perm ℕ} (h0 : π 0 = 0) (h1 : π 1 = 1)
      {ρ : ℕ → ℕ} {bound : Finset ℕ} {bL : ℕ → ℤ} {env : ℕ → Val P ar}
      (φ : TFOFormula P ar)
      (hp : ∀ a ∈ paramsFormula φ, π (ρ a) = ρ a)
      (hs : IsBoundStratifiedAt memPred hmem bound bL φ)
      (hnu : ∀ z ∈ freeBVarsFormula φ, ¬ IsUnstrat (env z)) :
      s3EvalFormula memPred hmem ρ (permVal π ∘ env) φ ↔
        s3EvalFormula memPred hmem ρ env φ := by
    cases φ with
    | pred p args =>
      rw [isBoundStratifiedAt_pred] at hs
      rcases hs with ⟨rfl, l, hs0, hs1⟩
      rw [s3EvalFormula_pred_def, s3EvalFormula_pred_def, dite_eq_left rfl, dite_eq_left rfl]
      have ha : ∀ i a, a ∈ paramsTerm (args i) → π (ρ a) = ρ a :=
        fun i a ha ↦ hp a (mem_finUnion_iff.mpr ⟨i, ha⟩)
      have hn : ∀ i z, z ∈ freeBVarsTerm (args i) → ¬ IsUnstrat (env z) :=
        fun i z hz ↦ hnu z (mem_finUnion_iff.mpr ⟨i, hz⟩)
      rw [s3EvalTerm_permVal p hmem h0 h1 _ (ha _) hs0 (hn _),
        s3EvalTerm_permVal p hmem h0 h1 _ (ha _) hs1 (hn _)]
      exact permVal_memVal h0 h1
        (not_isUnstrat_s3EvalTerm_of_strat p hmem ρ hs0 (hn _))
        (not_isUnstrat_s3EvalTerm_of_strat p hmem ρ hs1 (hn _))
    | eq s₁ s₂ =>
      rw [isBoundStratifiedAt_eq] at hs
      rcases hs with ⟨l, hs₁, hs₂⟩
      have ha₁ : ∀ a ∈ paramsTerm s₁, π (ρ a) = ρ a :=
        fun a ha ↦ hp a (Finset.mem_union_left _ ha)
      have ha₂ : ∀ a ∈ paramsTerm s₂, π (ρ a) = ρ a :=
        fun a ha ↦ hp a (Finset.mem_union_right _ ha)
      have hn₁ : ∀ z ∈ freeBVarsTerm s₁, ¬ IsUnstrat (env z) :=
        fun z hz ↦ hnu z (Finset.mem_union_left _ hz)
      have hn₂ : ∀ z ∈ freeBVarsTerm s₂, ¬ IsUnstrat (env z) :=
        fun z hz ↦ hnu z (Finset.mem_union_right _ hz)
      rw [s3EvalFormula_eq, s3EvalFormula_eq,
        s3EvalTerm_permVal memPred hmem h0 h1 s₁ ha₁ hs₁ hn₁,
        s3EvalTerm_permVal memPred hmem h0 h1 s₂ ha₂ hs₂ hn₂]
      exact permVal_eqVal h0 h1
        (not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ hs₁ hn₁)
        (not_isUnstrat_s3EvalTerm_of_strat memPred hmem ρ hs₂ hn₂)
    | neg ψ =>
      rw [isBoundStratifiedAt_neg] at hs
      rw [s3EvalFormula_neg, s3EvalFormula_neg]
      exact not_congr (s3EvalFormula_permVal memPred hmem h0 h1 ψ hp hs hnu)
    | and ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_and] at hs
      rw [s3EvalFormula_and, s3EvalFormula_and,
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₁
          (fun a ha ↦ hp a (Finset.mem_union_left _ ha)) hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₂
          (fun a ha ↦ hp a (Finset.mem_union_right _ ha)) hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | or ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_or] at hs
      rw [s3EvalFormula_or, s3EvalFormula_or,
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₁
          (fun a ha ↦ hp a (Finset.mem_union_left _ ha)) hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₂
          (fun a ha ↦ hp a (Finset.mem_union_right _ ha)) hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | imp ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_imp] at hs
      rw [s3EvalFormula_imp, s3EvalFormula_imp,
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₁
          (fun a ha ↦ hp a (Finset.mem_union_left _ ha)) hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₂
          (fun a ha ↦ hp a (Finset.mem_union_right _ ha)) hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | iff ψ₁ ψ₂ =>
      rw [isBoundStratifiedAt_iff] at hs
      rw [s3EvalFormula_iff, s3EvalFormula_iff,
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₁
          (fun a ha ↦ hp a (Finset.mem_union_left _ ha)) hs.1
          (fun z hz ↦ hnu z (Finset.mem_union_left _ hz)),
        s3EvalFormula_permVal memPred hmem h0 h1 ψ₂
          (fun a ha ↦ hp a (Finset.mem_union_right _ ha)) hs.2
          (fun z hz ↦ hnu z (Finset.mem_union_right _ hz))]
    | all w ψ =>
      rw [isBoundStratifiedAt_all] at hs
      rcases hs with ⟨l, hψ⟩
      rw [s3EvalFormula_all, s3EvalFormula_all]
      constructor <;> intro h d
      · have hu : Function.update (permVal π ∘ env) w (.par (π d)) =
            permVal π ∘ Function.update env w (.par d) := by
          ext z; by_cases hzw : z = w <;> simp [Function.update, hzw, permVal]
        exact (s3EvalFormula_permVal memPred hmem h0 h1 ψ hp hψ fun z hz ↦ by
          by_cases hzw : z = w
          · subst hzw; simp [isUnstrat_par]
          · rw [Function.update_of_ne hzw]
            exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)).mp (hu ▸ h (π d))
      · have hu : Function.update (permVal π ∘ env) w (.par d) =
            permVal π ∘ Function.update env w (.par (π.symm d)) := by
          ext z; by_cases hzw : z = w <;> simp [Function.update, hzw, permVal]
        rw [hu]
        exact (s3EvalFormula_permVal memPred hmem h0 h1 ψ hp hψ fun z hz ↦ by
          by_cases hzw : z = w
          · subst hzw; simp [isUnstrat_par]
          · rw [Function.update_of_ne hzw]
            exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)).mpr (h (π.symm d))
    | ex w ψ =>
      rw [isBoundStratifiedAt_ex] at hs
      rcases hs with ⟨l, hψ⟩
      rw [s3EvalFormula_ex, s3EvalFormula_ex]
      constructor
      · rintro ⟨d, hd⟩
        have hu : Function.update (permVal π ∘ env) w (.par d) =
            permVal π ∘ Function.update env w (.par (π.symm d)) := by
          ext z; by_cases hzw : z = w <;> simp [Function.update, hzw, permVal]
        rw [hu] at hd
        exact ⟨π.symm d, (s3EvalFormula_permVal memPred hmem h0 h1 ψ hp hψ fun z hz ↦ by
          by_cases hzw : z = w
          · subst hzw; simp [isUnstrat_par]
          · rw [Function.update_of_ne hzw]
            exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)).mp hd⟩
      · rintro ⟨d, hd⟩
        have hu : Function.update (permVal π ∘ env) w (.par (π d)) =
            permVal π ∘ Function.update env w (.par d) := by
          ext z; by_cases hzw : z = w <;> simp [Function.update, hzw, permVal]
        refine ⟨π d, hu ▸ (s3EvalFormula_permVal memPred hmem h0 h1 ψ hp hψ fun z hz ↦ by
          by_cases hzw : z = w
          · subst hzw; simp [isUnstrat_par]
          · rw [Function.update_of_ne hzw]
            exact hnu z (Finset.mem_erase.mpr ⟨hzw, hz⟩)).mpr hd⟩
end

/-- No stratified set abstract evaluates to a set with extension `{e | parClass e % 2 = 0}`. -/
theorem s3Eval_tfo_ne_even (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) {x : ℕ} {φ : TFOFormula P ar}
    (ht : LocallyClosedTerm (.tfo x φ)) (hs : IsStratified memPred hmem φ) :
    extOf (s3EvalTerm memPred hmem ρ env (.tfo x φ)) ≠ {e : ℕ | parClass e % 2 = 0} := by
  let B : Finset ℕ := insert 0 (insert 1 (Finset.image ρ (paramsFormula φ)))
  let M : ℕ := B.max' (Finset.insert_nonempty _ _) + 1
  have hlt : ∀ b ∈ B, b < M := fun b hb ↦ Nat.lt_succ_of_le (B.le_max' b hb)
  let π : Equiv.Perm ℕ := Equiv.swap (2 * M) (2 * M + 1)
  have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hπ1 : π 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hπp : ∀ a ∈ paramsFormula φ, π (ρ a) = ρ a := fun a ha ↦ by
    have hltρ : ρ a < M := hlt (ρ a) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem ρ ha)))
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hb : IsStratTfoBody memPred hmem x φ := isStratTfoBody_of_isStratified ht hs
  have hfree : ∀ z ∈ freeBVarsTerm (.tfo x φ), ¬ IsUnstrat (env z) := fun z hz ↦
    False.elim (Finset.notMem_empty z (ht ▸ hz))
  have hsub : freeBVarsFormula φ ⊆ {x} := fun z hz ↦ by
    by_contra hzx
    exact Finset.notMem_empty z
      (ht ▸ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hzx, hz⟩)
  have heval : s3EvalTerm memPred hmem ρ env (.tfo x φ) =
      .strat {d | s3EvalFormula memPred hmem ρ (Function.update env x (.par d)) φ} := by
    rw [s3EvalTerm_tfo_def]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨hb, hfree⟩)
  have hperm := s3EvalFormula_permVal memPred hmem hπ0 hπ1
    (env := Function.update env x (.par (2 * M))) φ hπp
    ((isStratTfoBody_iff memPred hmem x φ).mp hb) fun z hz ↦ by
      rcases Finset.mem_singleton.mp (hsub hz) with rfl
      simp [Function.update_self, isUnstrat_par]
  have hcongr : s3EvalFormula memPred hmem ρ
        (permVal π ∘ Function.update env x (.par (2 * M))) φ ↔
      s3EvalFormula memPred hmem ρ (Function.update env x (.par (2 * M + 1))) φ :=
    s3EvalFormula_congr memPred hmem φ (fun _ _ ↦ rfl) fun z hz ↦ by
      rcases Finset.mem_singleton.mp (hsub hz) with rfl
      simp [Function.update_self, permVal, π, Equiv.swap_apply_left]
  intro heq
  have heven : 2 * M ∈ extOf (s3EvalTerm memPred hmem ρ env (.tfo x φ)) := by
    rw [heq, Set.mem_ofPred_eq, parClass_of_gt_one (by omega)]
    omega
  have hodd : 2 * M + 1 ∉ extOf (s3EvalTerm memPred hmem ρ env (.tfo x φ)) := by
    rw [heq, Set.mem_ofPred_eq, parClass_of_gt_one (by omega)]
    omega
  rw [heval, extOf_strat, Set.mem_ofPred_eq] at heven hodd
  exact hodd (hcongr.mp (hperm.mpr heven))

/-- Every axiom sequent in `nfTennantAxioms` holds in `s3EvalFormula` under any
`s3ExtClosed` variable assignment. -/
theorem s3EvalFormula_nfTennantAxioms (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) {env : ℕ → Val P ar} (hex : ∀ z, s3ExtClosed (env z))
    {s : Sequent P ar} (hs : nfTennantAxioms memPred hmem s) :
    ∃ ψ ∈ s.suc, s3EvalFormula memPred hmem ρ env ψ := by
  cases hs with
  | extAx =>
    refine ⟨extAxFormula memPred hmem, Multiset.mem_singleton_self _, ?_⟩
    rw [extAxFormula_def, s3EvalFormula_all]
    intro d₁
    rw [s3EvalFormula_all]
    intro d₂
    rw [s3EvalFormula_imp, s3EvalFormula_all]
    intro hm
    have hmem' := hm d₁
    rw [s3EvalFormula_iff, s3EvalFormula_memAtom, s3EvalFormula_memAtom,
      s3EvalTerm_bvar, s3EvalTerm_bvar, s3EvalTerm_bvar,
      Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_self,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_self] at hmem'
    have hd : memVal (.par d₁) (.par d₂) :=
      hmem'.mp ((memVal_par_iff d₁ (.par d₁)).mpr
        (by rw [extOf_par, Set.mem_ofPred_eq, parClass_idem]))
    rw [memVal_par_iff, extOf_par, Set.mem_ofPred_eq, parClass_idem] at hd
    rw [s3EvalFormula_eq, eqVal_def, s3EvalTerm_bvar, s3EvalTerm_bvar,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self,
      Function.update_self, toClass_par, toClass_par, Sum.inl.injEq]
    ext e
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hd]
  | extAxTfo t₁ x φ ht₁ ht₂ hstrat =>
    refine ⟨extAxInstanceFormula memPred hmem t₁ (.tfo x φ), Multiset.mem_singleton_self _, ?_⟩
    rw [extAxInstanceFormula_def]
    dsimp only
    rw [s3EvalFormula_imp, s3EvalFormula_all]
    intro hall
    let u₁ := s3EvalTerm memPred hmem ρ env t₁
    let u₂ := s3EvalTerm memPred hmem ρ env (.tfo x φ)
    have hu₁ : s3ExtClosed u₁ := s3ExtClosed_s3EvalTerm memPred hmem ρ hex t₁
    have hu₂ : s3ExtClosed u₂ := s3ExtClosed_s3EvalTerm memPred hmem ρ hex (.tfo x φ)
    have hmemd : ∀ d : ℕ, memVal (.par d) u₁ ↔ memVal (.par d) u₂ := fun d ↦ by
      have hd := hall d
      rw [s3EvalFormula_iff, s3EvalFormula_memAtom, s3EvalFormula_memAtom,
        s3EvalTerm_bvar, Function.update_self,
        s3EvalTerm_congr memPred hmem t₁ (fun _ _ ↦ rfl)
          (fun z hz ↦ False.elim (Finset.notMem_empty z (ht₁ ▸ hz))),
        s3EvalTerm_congr memPred hmem (.tfo x φ) (fun _ _ ↦ rfl)
          (fun z hz ↦ False.elim (Finset.notMem_empty z (ht₂ ▸ hz)))] at hd
      exact hd
    have hext : extOf u₁ = extOf u₂ := by
      ext e
      by_cases he1 : e = 1
      · subst he1
        have h0 := hmemd 0
        rw [memVal_par_iff, memVal_par_iff, parClass_zero] at h0
        rw [s3ExtClosed_iff] at hu₁ hu₂
        exact hu₁.trans (h0.trans hu₂.symm)
      · have hpe : parClass e = e := by
          rcases Nat.eq_zero_or_pos e with rfl | _
          · exact parClass_zero
          · exact parClass_of_gt_one (by omega)
        have he := hmemd e
        rw [memVal_par_iff, memVal_par_iff, hpe] at he
        exact he
    have hfree₂ : ∀ z ∈ freeBVarsTerm (.tfo x φ), ¬ IsUnstrat (env z) := fun z hz ↦
      False.elim (Finset.notMem_empty z (ht₂ ▸ hz))
    have hu₂_eval : u₂ =
        .strat {d | s3EvalFormula memPred hmem ρ (Function.update env x (.par d)) φ} := by
      rw [show u₂ = s3EvalTerm memPred hmem ρ env (.tfo x φ) from rfl, s3EvalTerm_tfo_def]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨isStratTfoBody_of_isStratified ht₂ hstrat, hfree₂⟩)
    have hne := s3Eval_tfo_ne_even memPred hmem ρ env ht₂ hstrat
    change extOf u₂ ≠ {e : ℕ | parClass e % 2 = 0} at hne
    have hc₁ : toClass u₁ = Sum.inl (extOf u₁) := by
      cases hu₁_case : u₁ with
      | par d => rw [toClass_par, extOf_par]
      | strat S => rw [toClass_strat, extOf_strat]
      | unstrat y χ =>
        exfalso; apply hne
        rw [← hext, hu₁_case, extOf_unstrat]
    have hc₂ : toClass u₂ = Sum.inl (extOf u₂) := by
      rw [hu₂_eval, toClass_strat, extOf_strat]
    rw [s3EvalFormula_eq, eqVal_def]
    change toClass u₁ = toClass u₂
    rw [hc₁, hc₂, hext]
  | absClosed y φ ht hstrat =>
    refine ⟨absFormula memPred hmem y φ, Multiset.mem_singleton_self _, ?_⟩
    set x := freshParam (nfAllBVarsFormula φ ∪ {y})
    change s3EvalFormula memPred hmem ρ env
      (.all x (.iff (memAtom memPred hmem (.bvar x) (.tfo y φ))
        (instBVarFormula y (.bvar x) φ)))
    rw [s3EvalFormula_all]
    intro d
    have hx : x ∉ nfAllBVarsFormula φ :=
      fun h ↦ freshParam_not_mem (nfAllBVarsFormula φ ∪ {y}) (Finset.mem_union_left _ h)
    have hsub : freeBVarsFormula φ ⊆ {y} := fun z hz ↦ by
      by_contra hzy
      exact Finset.notMem_empty z (ht ▸ Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hzy, hz⟩)
    have hb : IsStratTfoBody memPred hmem y φ := isStratTfoBody_of_isStratified ht hstrat
    have hfree : ∀ z ∈ freeBVarsTerm (.tfo y φ),
        ¬ IsUnstrat ((Function.update env x (.par d)) z) :=
      fun z hz ↦ False.elim (Finset.notMem_empty z (ht ▸ hz))
    have htfo : s3EvalTerm memPred hmem ρ (Function.update env x (.par d)) (.tfo y φ) =
        .strat {e | s3EvalFormula memPred hmem ρ
          (Function.update (Function.update env x (.par d)) y (.par e)) φ} := by
      rw [s3EvalTerm_tfo_def]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hb, hfree⟩)
    have hpcc : EquivVal (P := P) (ar := ar) (.par (parClass d)) (.par d) := by
      rw [equivVal_def]
      exact Or.inl (by rw [toClass_par, toClass_par, Sum.inl.injEq, parClass_idem])
    rw [s3EvalFormula_iff, s3EvalFormula_memAtom, s3EvalTerm_bvar, Function.update_self,
      htfo, memVal_par_iff, extOf_strat, Set.mem_ofPred_eq,
      s3EvalFormula_instBVar_fresh_bvar memPred hmem ρ _ φ hx, Function.update_self]
    exact s3EvalFormula_equivVal memPred hmem ρ (bound := {y}) (bL := fun _ ↦ -1)
      (fun z ↦ by
        by_cases hzy : z = y
        · subst hzy; simpa using hpcc
        · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
          exact equivVal_refl _)
      φ ((isStratTfoBody_iff memPred hmem y φ).mp hb) fun z hz ↦ by
        rcases Finset.mem_singleton.mp (hsub hz) with rfl
        simp [Function.update_self, isUnstrat_par]

end NFTRussellSymmetry

end Papers.arxiv_2412_01414
