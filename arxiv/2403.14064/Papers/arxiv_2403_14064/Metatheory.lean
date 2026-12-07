module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Lean4Lean: Towards a
   Verified Typechecker for Lean, in Lean", arXiv:2403.14064, https://arxiv.org/abs/2403.14064.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14064.Typing

/-!
# Metatheory of the Typing Judgment (Section 2.3)

This module formalizes all proved structural metatheorems of Section 2.3 (`main.tex:223-295`)
of Mario Carneiro, *Lean4Lean: Towards a Verified Typechecker for Lean, in Lean*
(`arXiv:2403.14064`):

- Lemma 2.1 (`lem:closedN`, `main.tex:225-240`):
  1. `VEnv.IsDefEq.closedN` — closedness of typed terms and types.
  2. `VEnv.IsDefEq.weakN` — context weakening.
  3. `VEnv.IsDefEq.instL` — universe level instantiation.
  4. `VEnv.IsDefEq.instN` / `VEnv.IsDefEq.instN_zero` — term substitution.
- Lemma 2.2 (`lem:defeqDF_l`, `main.tex:242-247`): `VEnv.IsDefEq.defeqDF_l` — context conversion.
- Lemma 2.3 (`lem:forallE_inv`, `main.tex:249-259`): `VEnv.HasType.forallE_inv` and
  `VEnv.HasType.forallE_isType` — inversion of dependent product types.
- Lemma 2.4 (`lem:sort_inv`, `main.tex:261-266`): `VEnv.HasType.sort_inv` and
  `VEnv.HasType.sort_self` — inversion of universe sorts.
- Theorem 2.5 (`thm:isType`, `main.tex:268-277`): `VEnv.IsDefEq.isType` / `VEnv.HasType.isType`
  — regularity (types of typed expressions are valid types in well-formed contexts).
- Lemma 2.6 (`lem:instDF`, `main.tex:279-294`): `VEnv.IsDefEq.instDF` — congruence of
  substitution under definitional equality (with explicit `E.OnCtx n Γ` as required by its
  invocation of Theorem 2.5), together with `instDF_fails_without_ctxWF`, a counterexample in
  `VEnv.empty` showing context well-formedness cannot be omitted.
-/

public section

namespace Papers.arxiv_2403_14064

/-! ### Lemma 2.1(1): Closedness (`lem:closedN`, `main.tex:227,235`) -/

private def EnvClosed (E : VEnv) : Prop :=
  (∀ c ci, E.constants c = some (some ci) → ci.type.ClosedN 0) ∧
  (∀ df, df ∈ E.defeqs → df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0)

private theorem isDefEq_closedN_aux {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (hE : EnvClosed E) (hΓ : CtxClosed Γ) (h : E.IsDefEq n Γ e₁ e₂ A) :
    e₁.ClosedN Γ.length ∧ e₂.ClosedN Γ.length ∧ A.ClosedN Γ.length := by
  induction h with
  | bvar hL =>
    exact ⟨(VExpr.closedN_bvar _ _).mpr hL.lt_length,
           (VExpr.closedN_bvar _ _).mpr hL.lt_length,
           hL.closedN hΓ⟩
  | symm _ ih =>
    rcases ih hΓ with ⟨h1, h2, hA⟩
    exact ⟨h2, h1, hA⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨h1, _, hA⟩
    rcases ih₂ hΓ with ⟨_, h3, _⟩
    exact ⟨h1, h3, hA⟩
  | sortDF =>
    exact ⟨VExpr.closedN_sort _ _, VExpr.closedN_sort _ _, VExpr.closedN_sort _ _⟩
  | constDF hc _ _ _ _ =>
    have hty := hE.1 _ _ hc
    refine ⟨VExpr.closedN_const _ _ _, VExpr.closedN_const _ _ _, ?_⟩
    exact ((VExpr.closedN_instL _ _ 0).mpr hty).mono (Nat.zero_le _)
  | lamDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hA, hA', _⟩
    rcases ih₂ (.cons hΓ hA) with ⟨he₁, he₂, hB⟩
    exact ⟨hA.lam he₁, hA'.lam he₂, hA.forallE hB⟩
  | forallEDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hA, hA', _⟩
    rcases ih₂ (.cons hΓ hA) with ⟨hB, hB', _⟩
    exact ⟨hA.forallE hB, hA'.forallE hB', VExpr.closedN_sort _ _⟩
  | appDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨hf₁, hf₂, hAB⟩
    rcases ih₂ hΓ with ⟨ha₁, ha₂, _⟩
    have hB := ((VExpr.closedN_forallE_iff _ _ _).mp hAB).2
    exact ⟨hf₁.app ha₁, hf₂.app ha₂, hB.inst_zero ha₁⟩
  | defeqDF _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨_, hB, _⟩
    rcases ih₂ hΓ with ⟨he₁, he₂, _⟩
    exact ⟨he₁, he₂, hB⟩
  | beta _ _ ih₁ ih₂ =>
    rcases ih₂ hΓ with ⟨he', _, hA⟩
    rcases ih₁ (.cons hΓ hA) with ⟨he, _, hB⟩
    exact ⟨(hA.lam he).app he', he.inst_zero he', hB.inst_zero he'⟩
  | @eta Γ' _ _ _ _ ih =>
    rcases ih hΓ with ⟨he, _, hAB⟩
    have hA := ((VExpr.closedN_forallE_iff _ _ _).mp hAB).1
    have hb0 : (VExpr.bvar 0).ClosedN (Γ'.length + 1) :=
      (VExpr.closedN_bvar 0 (Γ'.length + 1)).mpr (Nat.zero_lt_succ _)
    exact ⟨hA.lam ((he.liftN 1 0).app hb0), he, hAB⟩
  | proofIrrel _ _ _ _ ih₂ ih₃ =>
    rcases ih₂ hΓ with ⟨hh, _, hp⟩
    rcases ih₃ hΓ with ⟨hh', _, _⟩
    exact ⟨hh, hh', hp⟩
  | extra hdf _ _ =>
    rcases hE.2 _ hdf with ⟨hl, hr, hty⟩
    exact ⟨((VExpr.closedN_instL _ _ 0).mpr hl).mono (Nat.zero_le _),
           ((VExpr.closedN_instL _ _ 0).mpr hr).mono (Nat.zero_le _),
           ((VExpr.closedN_instL _ _ 0).mpr hty).mono (Nat.zero_le _)⟩

private theorem ordered_envClosed {E : VEnv} (hE : E.Ordered) : EnvClosed E := by
  induction hE with
  | empty =>
    refine ⟨fun _ _ h ↦ ?_, fun _ h ↦ ?_⟩
    · rw [VEnv.empty_constants] at h; cases h
    · exact ((VEnv.empty_defeqs _).mp h).elim
  | @const E c ci _ _ hty ih =>
    refine ⟨fun name val hval ↦ ?_, fun df hdf ↦ ih.2 df ((VEnv.addConst_defeqs E c ci df).mp hdf)⟩
    by_cases hne : name = c
    · subst hne
      rw [VEnv.addConst_constants_self] at hval
      injection hval with hval'
      injection hval' with hci
      subst hci
      rcases (VEnv.isType_iff).mp hty with ⟨l, hl⟩
      exact (isDefEq_closedN_aux ih .nil ((VEnv.hasType_iff).mp hl)).1
    · rw [VEnv.addConst_constants_ne E ci hne] at hval
      exact ih.1 name val hval
  | @block E c _ _ ih =>
    refine ⟨fun name val hval ↦ ?_, fun df hdf ↦ ih.2 df ((VEnv.blockConst_defeqs E c df).mp hdf)⟩
    by_cases hne : name = c
    · subst hne
      rw [VEnv.blockConst_constants_self] at hval
      cases hval
    · rw [VEnv.blockConst_constants_ne E hne] at hval
      exact ih.1 name val hval
  | @defeq E df _ hl hr ih =>
    refine ⟨fun name val hval ↦ ih.1 name val ((VEnv.addDefEq_constants E df name) ▸ hval), ?_⟩
    intro d hd
    rcases (VEnv.addDefEq_defeqs_iff E df d).mp hd with hd' | rfl
    · exact ih.2 d hd'
    · have h1 := isDefEq_closedN_aux ih .nil ((VEnv.hasType_iff).mp hl)
      have h2 := isDefEq_closedN_aux ih .nil ((VEnv.hasType_iff).mp hr)
      exact ⟨h1.1, h2.1, h1.2.2⟩

/-- Every constant type in an ordered environment is closed (`ClosedN 0`). -/
theorem VEnv.Ordered.const_closedN {E : VEnv} (hE : E.Ordered) {c : Lean.Name} {ci : VConstant}
    (hc : E.constants c = some (some ci)) : ci.type.ClosedN 0 :=
  (ordered_envClosed hE).1 c ci hc

/-- Every extra definitional equality in an ordered environment has closed terms and type. -/
theorem VEnv.Ordered.defeq_closedN {E : VEnv} (hE : E.Ordered) {df : VDefEq}
    (hdf : df ∈ E.defeqs) : df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 :=
  (ordered_envClosed hE).2 df hdf

/-- **Lemma 2.1(1)** (`lem:closedN`, `IsDefEq.closedN`, `main.tex:227,235`): in a well-formed
environment and closed context `Γ`, every derivable `Γ ⊢ e₁ ≡ e₂ : α` has `e₁`, `e₂`, and `α`
closed at `Γ.length`. -/
theorem VEnv.IsDefEq.closedN {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (hE : E.Ordered) (hΓ : CtxClosed Γ) (h : E.IsDefEq n Γ e₁ e₂ A) :
    e₁.ClosedN Γ.length ∧ e₂.ClosedN Γ.length ∧ A.ClosedN Γ.length :=
  isDefEq_closedN_aux (ordered_envClosed hE) hΓ h

/-! ### Lemma 2.1(2): Weakening (`lem:closedN`, `IsDefEq.weakN`, `main.tex:228,236`) -/

/-- **Lemma 2.1(2)** (`lem:closedN`, `IsDefEq.weakN`, `main.tex:228,236`): context weakening.
If `Γ, Γ' ⊢ e₁ ≡ e₂ : α` in an ordered environment, then `Γ, Δ, Γ' ⊢ e₁ ≡ e₂ : α` (with free
de Bruijn indices lifted across `Δ`). -/
theorem VEnv.IsDefEq.weakN {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {e₁ e₂ A : VExpr}
    (hE : E.Ordered) (hW : WeakN m k Γ₁ Γ₂) (h : E.IsDefEq n Γ₁ e₁ e₂ A) :
    E.IsDefEq n Γ₂ (e₁.liftN m k) (e₂.liftN m k) (A.liftN m k) := by
  induction h generalizing k Γ₂ with
  | @bvar _ i _ hL =>
    simp only [VExpr.liftN_bvar]
    by_cases hi : i < k
    · have hL' := hW.lookup hL
      simp only [hi, ↓reduceIte] at hL' ⊢
      exact .bvar hL'
    · have hL' := hW.lookup hL
      simp only [hi, ↓reduceIte] at hL' ⊢
      exact .bvar hL'
  | symm _ ih =>
    exact .symm (ih hW)
  | trans _ _ ih₁ ih₂ =>
    exact .trans (ih₁ hW) (ih₂ hW)
  | sortDF h₁ h₂ heq =>
    simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.sortDF h₁ h₂ heq
  | @constDF _ _ ci ls₁ _ hc h₁ h₂ hlen heq =>
    have hcl : (ci.type.instL ls₁).ClosedN 0 :=
      (VExpr.closedN_instL ci.type ls₁ 0).mpr (hE.const_closedN hc)
    simp only [VExpr.liftN_const, hcl.liftN_eq m (Nat.zero_le k)]
    exact .constDF hc h₁ h₂ hlen heq
  | lamDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hW
    simp only [VExpr.liftN_sort] at h1
    simp only [VExpr.liftN_lam, VExpr.liftN_forallE]
    exact .lamDF h1 (ih₂ (.succ hW))
  | forallEDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hW
    have h2 := ih₂ (.succ hW)
    simp only [VExpr.liftN_sort] at h1 h2
    simp only [VExpr.liftN_forallE, VExpr.liftN_sort]
    exact .forallEDF h1 h2
  | @appDF _ _ _ a₁ _ _ B _ _ ih₁ ih₂ =>
    have h1 := ih₁ hW
    simp only [VExpr.liftN_forallE] at h1
    simp only [VExpr.liftN_app]
    have hhi := VExpr.liftN_inst_hi B a₁ (n := m) (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    simp only [Nat.sub_zero] at hhi
    rw [hhi]
    exact .appDF h1 (ih₂ hW)
  | defeqDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hW
    simp only [VExpr.liftN_sort] at h1
    exact .defeqDF h1 (ih₂ hW)
  | @beta _ _ e e' B _ _ ih₁ ih₂ =>
    simp only [VExpr.liftN_app, VExpr.liftN_lam]
    have hhi₁ := VExpr.liftN_inst_hi e e' (n := m) (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    have hhi₂ := VExpr.liftN_inst_hi B e' (n := m) (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    simp only [Nat.sub_zero] at hhi₁ hhi₂
    rw [hhi₁, hhi₂]
    exact .beta (ih₁ (.succ hW)) (ih₂ hW)
  | @eta _ e A B _ ih =>
    have h1 := ih hW
    simp only [VExpr.liftN_forallE] at h1
    simp only [VExpr.liftN_lam, VExpr.liftN_app, VExpr.liftN_bvar, Nat.zero_lt_succ, ↓reduceIte,
      VExpr.liftN_forallE]
    have hcomm := VExpr.liftN_liftN_comm e (k₁ := k) (k₂ := 0) (n₁ := m) (n₂ := 1) (Nat.zero_le k)
    rw [← hcomm]
    exact .eta h1
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    have h1 := ih₁ hW
    simp only [VExpr.liftN_sort] at h1
    exact .proofIrrel h1 (ih₂ hW) (ih₃ hW)
  | @extra _ df ls hdf hls hlen =>
    rcases hE.defeq_closedN hdf with ⟨hl, hr, hty⟩
    have hl' := ((VExpr.closedN_instL df.lhs ls 0).mpr hl).liftN_eq m (Nat.zero_le k)
    have hr' := ((VExpr.closedN_instL df.rhs ls 0).mpr hr).liftN_eq m (Nat.zero_le k)
    have hty' := ((VExpr.closedN_instL df.type ls 0).mpr hty).liftN_eq m (Nat.zero_le k)
    rw [hl', hr', hty']
    exact .extra hdf hls hlen

/-- Weakening specialized to `HasType`. -/
theorem VEnv.HasType.weakN {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {e A : VExpr}
    (hE : E.Ordered) (hW : WeakN m k Γ₁ Γ₂) (h : E.HasType n Γ₁ e A) :
    E.HasType n Γ₂ (e.liftN m k) (A.liftN m k) :=
  (VEnv.hasType_iff).mpr (VEnv.IsDefEq.weakN hE hW ((VEnv.hasType_iff).mp h))

/-- Weakening specialized to `IsType`. -/
theorem VEnv.IsType.weakN {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {A : VExpr}
    (hE : E.Ordered) (hW : WeakN m k Γ₁ Γ₂) (h : E.IsType n Γ₁ A) :
    E.IsType n Γ₂ (A.liftN m k) := by
  rcases (VEnv.isType_iff).mp h with ⟨l, hl⟩
  have hw := VEnv.HasType.weakN hE hW hl
  simp only [VExpr.liftN_sort] at hw
  exact (VEnv.isType_iff).mpr ⟨l, hw⟩

/-- Weakening specialized to `IsDefEqU`. -/
theorem VEnv.IsDefEqU.weakN {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {e₁ e₂ : VExpr}
    (hE : E.Ordered) (hW : WeakN m k Γ₁ Γ₂) (h : E.IsDefEqU n Γ₁ e₁ e₂) :
    E.IsDefEqU n Γ₂ (e₁.liftN m k) (e₂.liftN m k) := by
  rcases (VEnv.isDefEqU_iff).mp h with ⟨A, hA⟩
  exact (VEnv.isDefEqU_iff).mpr ⟨A.liftN m k, VEnv.IsDefEq.weakN hE hW hA⟩

/-! ### Lemma 2.1(3): Level Instantiation (`lem:closedN`, `IsDefEq.instL`, `main.tex:229,237`) -/

/-- **Lemma 2.1(3)** (`lem:closedN`, `IsDefEq.instL`, `main.tex:229,237`): instantiating universe
parameters with well-formed levels preserves typing and definitional equality. -/
theorem VEnv.IsDefEq.instL {E : VEnv} {n n' : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    {ls : List VLevel} (h : E.IsDefEq n Γ e₁ e₂ A) (hls : ∀ l ∈ ls, l.WF n') :
    E.IsDefEq n' (Γ.map (·.instL ls)) (e₁.instL ls) (e₂.instL ls) (A.instL ls) := by
  induction h with
  | bvar hL =>
    simp only [VExpr.instL_bvar]
    exact .bvar (hL.instL ls)
  | symm _ ih =>
    exact .symm ih
  | trans _ _ ih₁ ih₂ =>
    exact .trans ih₁ ih₂
  | sortDF _ _ heq =>
    simp only [VExpr.instL_sort, VLevel.inst_succ]
    exact .sortDF (VLevel.wf_inst hls) (VLevel.wf_inst hls) (heq.inst_left ls)
  | @constDF _ c ci ls₁ ls₂ hc _ _ hlen heq =>
    simp only [VExpr.instL_const, VExpr.instL_instL]
    refine .constDF hc ?_ ?_ (by simp only [List.length_map, hlen])
      (VLevel.forall₂_equiv_map_inst heq ls)
    · intro l hl
      rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
      exact VLevel.wf_inst hls
    · intro l hl
      rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
      exact VLevel.wf_inst hls
  | lamDF _ _ ih₁ ih₂ =>
    simp only [VExpr.instL_sort] at ih₁
    simp only [List.map_cons] at ih₂
    simp only [VExpr.instL_lam, VExpr.instL_forallE]
    exact .lamDF ih₁ ih₂
  | forallEDF _ _ ih₁ ih₂ =>
    simp only [VExpr.instL_sort] at ih₁
    simp only [List.map_cons, VExpr.instL_sort] at ih₂
    simp only [VExpr.instL_forallE, VExpr.instL_sort, VLevel.inst_imax]
    exact .forallEDF ih₁ ih₂
  | appDF _ _ ih₁ ih₂ =>
    simp only [VExpr.instL_forallE] at ih₁
    simp only [VExpr.instL_app, VExpr.instL_inst]
    exact .appDF ih₁ ih₂
  | defeqDF _ _ ih₁ ih₂ =>
    simp only [VExpr.instL_sort] at ih₁
    exact .defeqDF ih₁ ih₂
  | beta _ _ ih₁ ih₂ =>
    simp only [List.map_cons] at ih₁
    simp only [VExpr.instL_app, VExpr.instL_lam, VExpr.instL_inst]
    exact .beta ih₁ ih₂
  | eta _ ih =>
    simp only [VExpr.instL_forallE] at ih
    simp only [VExpr.instL_lam, VExpr.instL_app, VExpr.instL_liftN, VExpr.instL_bvar,
      VExpr.instL_forallE]
    exact .eta ih
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    simp only [VExpr.instL_sort, VLevel.inst_zero] at ih₁
    exact .proofIrrel ih₁ ih₂ ih₃
  | @extra _ df ls₁ hdf _ hlen =>
    simp only [VExpr.instL_instL]
    refine .extra hdf ?_ (by simp only [List.length_map, hlen])
    intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩
    exact VLevel.wf_inst hls

/-- Level instantiation specialized to `IsType`. -/
theorem VEnv.IsType.instL {E : VEnv} {n n' : ℕ} {Γ : List VExpr} {A : VExpr}
    {ls : List VLevel} (h : E.IsType n Γ A) (hls : ∀ l ∈ ls, l.WF n') :
    E.IsType n' (Γ.map (·.instL ls)) (A.instL ls) := by
  rcases (VEnv.isType_iff).mp h with ⟨l, hl⟩
  have hinst := VEnv.IsDefEq.instL ((VEnv.hasType_iff).mp hl) hls
  simp only [VExpr.instL_sort] at hinst
  exact (VEnv.isType_iff).mpr ⟨l.inst ls, (VEnv.hasType_iff).mpr hinst⟩

/-! ### Lemma 2.1(4): Term Substitution (`lem:closedN`, `IsDefEq.instN`, `main.tex:230,238`) -/

/-- **Lemma 2.1(4)** (generalized form, `lem:closedN`, `IsDefEq.instN`, `main.tex:230,238`):
substituting a well-typed term `e₀ : B` at arbitrary binder depth `k` preserves definitional
equality. -/
theorem VEnv.IsDefEq.instN {E : VEnv} {n k : ℕ} {e₀ B : VExpr} {Γ₀ Γ₁ Γ₂ : List VExpr}
    {e₁ e₂ A : VExpr} (hE : E.Ordered) (hI : InstN e₀ B Γ₀ k Γ₁ Γ₂)
    (h : E.IsDefEq n Γ₁ e₁ e₂ A) (h₀ : E.HasType n Γ₀ e₀ B) :
    E.IsDefEq n Γ₂ (e₁.inst e₀ k) (e₂.inst e₀ k) (A.inst e₀ k) := by
  induction h generalizing k Γ₂ with
  | @bvar _ i _ hL =>
    simp only [VExpr.inst_bvar]
    rcases hI.lookup hL with ⟨hlt, hL2⟩ | ⟨heq, hty⟩ | ⟨hgt, hL2⟩
    · simp only [hlt, ↓reduceIte]
      exact .bvar hL2
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [hty]
      exact VEnv.IsDefEq.weakN hE hI.weakN ((VEnv.hasType_iff).mp h₀)
    · have h1 : ¬ (i < k) := by omega
      have h2 : ¬ (i = k) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact .bvar hL2
  | symm _ ih =>
    exact .symm (ih hI)
  | trans _ _ ih₁ ih₂ =>
    exact .trans (ih₁ hI) (ih₂ hI)
  | sortDF h₁ h₂ heq =>
    simpa only [VExpr.inst_sort] using VEnv.IsDefEq.sortDF h₁ h₂ heq
  | @constDF _ _ ci ls₁ _ hc h₁ h₂ hlen heq =>
    have hcl := (VExpr.closedN_instL ci.type ls₁ 0).mpr (hE.const_closedN hc)
    simp only [VExpr.inst_const, hcl.inst_eq e₀ (Nat.zero_le k)]
    exact .constDF hc h₁ h₂ hlen heq
  | lamDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hI
    simp only [VExpr.inst_sort] at h1
    simp only [VExpr.inst_lam, VExpr.inst_forallE]
    exact .lamDF h1 (ih₂ (.succ hI))
  | forallEDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hI
    have h2 := ih₂ (.succ hI)
    simp only [VExpr.inst_sort] at h1 h2
    simp only [VExpr.inst_forallE, VExpr.inst_sort]
    exact .forallEDF h1 h2
  | @appDF _ _ _ a₁ _ _ C _ _ ih₁ ih₂ =>
    have h1 := ih₁ hI
    simp only [VExpr.inst_forallE] at h1
    simp only [VExpr.inst_app]
    have hcomm := VExpr.inst_inst_comm C a₁ e₀ (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    simp only [Nat.sub_zero] at hcomm
    rw [hcomm]
    exact .appDF h1 (ih₂ hI)
  | defeqDF _ _ ih₁ ih₂ =>
    have h1 := ih₁ hI
    simp only [VExpr.inst_sort] at h1
    exact .defeqDF h1 (ih₂ hI)
  | @beta _ _ e e' C _ _ ih₁ ih₂ =>
    simp only [VExpr.inst_app, VExpr.inst_lam]
    have hc₁ := VExpr.inst_inst_comm e e' e₀ (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    have hc₂ := VExpr.inst_inst_comm C e' e₀ (k₁ := 0) (k₂ := k) (Nat.zero_le k)
    simp only [Nat.sub_zero] at hc₁ hc₂
    rw [hc₁, hc₂]
    exact .beta (ih₁ (.succ hI)) (ih₂ hI)
  | @eta _ e A' C _ ih =>
    have h1 := ih hI
    simp only [VExpr.inst_forallE] at h1
    simp only [VExpr.inst_lam, VExpr.inst_app, VExpr.inst_bvar, Nat.zero_lt_succ, ↓reduceIte,
      VExpr.inst_forallE]
    have hlo := VExpr.liftN_inst_lo e e₀ (n := 1) (k₁ := k) (k₂ := 0) (Nat.zero_le k)
    rw [← hlo]
    exact .eta h1
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ =>
    have h1 := ih₁ hI
    simp only [VExpr.inst_sort] at h1
    exact .proofIrrel h1 (ih₂ hI) (ih₃ hI)
  | @extra _ df ls hdf hls hlen =>
    rcases hE.defeq_closedN hdf with ⟨hl, hr, hty⟩
    have hl' := ((VExpr.closedN_instL df.lhs ls 0).mpr hl).inst_eq e₀ (Nat.zero_le k)
    have hr' := ((VExpr.closedN_instL df.rhs ls 0).mpr hr).inst_eq e₀ (Nat.zero_le k)
    have hty' := ((VExpr.closedN_instL df.type ls 0).mpr hty).inst_eq e₀ (Nat.zero_le k)
    rw [hl', hr', hty']
    exact .extra hdf hls hlen

/-- **Lemma 2.1(4)** (`lem:closedN`, `IsDefEq.instN`, `main.tex:230`): top-level substitution
at index `0`. If `Γ, x : β ⊢ e₁ ≡ e₂ : α` and `Γ ⊢ e₀ : β`, then
`Γ ⊢ e₁[x ↦ e₀] ≡ e₂[x ↦ e₀] : α[x ↦ e₀]`. -/
theorem VEnv.IsDefEq.instN_zero {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₀ B e₁ e₂ A : VExpr}
    (hE : E.Ordered) (h : E.IsDefEq n (B :: Γ) e₁ e₂ A) (h₀ : E.HasType n Γ e₀ B) :
    E.IsDefEq n Γ (e₁.inst e₀ 0) (e₂.inst e₀ 0) (A.inst e₀ 0) :=
  VEnv.IsDefEq.instN hE .zero h h₀

/-! ### Lemma 2.2: Context Conversion (`lem:defeqDF_l`, `main.tex:242-247`) -/

/-- **Lemma 2.2** (`lem:defeqDF_l`, `IsDefEq.defeqDF_l`, `main.tex:242-247`): if
`Γ, x : α ⊢ e₁ ≡ e₂ : β` and `Γ ⊢ α ≡ α' : U_l`, then `Γ, x : α' ⊢ e₁ ≡ e₂ : β`. -/
theorem VEnv.IsDefEq.defeqDF_l {E : VEnv} {n : ℕ} {Γ : List VExpr} {α α' e₁ e₂ β : VExpr}
    {l : VLevel} (hE : E.Ordered) (h : E.IsDefEq n (α :: Γ) e₁ e₂ β)
    (hα : E.IsDefEq n Γ α α' (.sort l)) :
    E.IsDefEq n (α' :: Γ) e₁ e₂ β := by
  have hW1 : WeakN 1 0 Γ (α' :: Γ) := .step .id
  have hα' : E.IsDefEq n (α' :: Γ) α'.lift α.lift (.sort l) := by
    have hw := VEnv.IsDefEq.weakN hE hW1 hα.symm
    simpa only [VExpr.liftN_sort] using hw
  have hx : E.HasType n (α' :: Γ) (.bvar 0) α.lift :=
    (VEnv.hasType_iff).mpr (.defeqDF hα' (.bvar .zero))
  have hW2 : WeakN 1 1 (α :: Γ) (α.lift :: α' :: Γ) := .succ hW1
  have hw : E.IsDefEq n (α.lift :: α' :: Γ) (e₁.liftN 1 1) (e₂.liftN 1 1) (β.liftN 1 1) :=
    VEnv.IsDefEq.weakN hE hW2 h
  simpa only [VExpr.inst_bvar_zero_liftN] using VEnv.IsDefEq.instN_zero hE hw hx

/-! ### Lemma 2.3: Inversion for `forallE` (`lem:forallE_inv`, `main.tex:249-259`) -/

private theorem inst_bvar_zero_eq_non_bvar {i : ℕ} {e' target : VExpr}
    (h : (VExpr.bvar i).inst e' 0 = target) (hne : ∀ j, target ≠ .bvar j) :
    e' = target := by
  cases i with
  | zero =>
    simpa only [VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero] using h
  | succ j =>
    simp only [VExpr.inst_bvar, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel] at h
    exact (hne j h.symm).elim

private def EnvForallEInv (E : VEnv) : Prop :=
  ∀ df α β, df ∈ E.defeqs →
    (df.lhs = .forallE α β ∨ df.rhs = .forallE α β) →
    E.IsType df.uvars [] α ∧ E.IsType df.uvars [α] β

private theorem isDefEq_forallE_inv_aux {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ γ α β : VExpr}
    (hE : E.Ordered) (hInv : EnvForallEInv E) (h : E.IsDefEq n Γ e₁ e₂ γ)
    (heq : e₁ = .forallE α β ∨ e₂ = .forallE α β) :
    E.IsType n Γ α ∧ E.IsType n (α :: Γ) β := by
  induction h generalizing α β with
  | bvar => rcases heq with h | h <;> cases h
  | symm _ ih => exact ih heq.symm
  | trans _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · exact ih₁ (Or.inl h)
    · exact ih₂ (Or.inr h)
  | sortDF => rcases heq with h | h <;> cases h
  | constDF => rcases heq with h | h <;> cases h
  | lamDF => rcases heq with h | h <;> cases h
  | @forallEDF Γ A A' B B' l₁ l₂ hA hB _ _ =>
    rcases heq with h | h
    · injection h with h1 h2
      subst h1; subst h2
      exact ⟨(VEnv.isType_iff).mpr ⟨l₁, hA.hasType_left⟩,
             (VEnv.isType_iff).mpr ⟨l₂, hB.hasType_left⟩⟩
    · injection h with h1 h2
      subst h1; subst h2
      refine ⟨(VEnv.isType_iff).mpr ⟨l₁, hA.hasType_right⟩, ?_⟩
      have hB' : E.HasType n (A :: Γ) B' (.sort l₂) := hB.hasType_right
      exact (VEnv.isType_iff).mpr
        ⟨l₂, (VEnv.hasType_iff).mpr (VEnv.IsDefEq.defeqDF_l hE ((VEnv.hasType_iff).mp hB') hA)⟩
  | appDF => rcases heq with h | h <;> cases h
  | defeqDF _ _ _ ih => exact ih heq
  | @beta Γ A e e' B he he' ih₁ ih₂ =>
    rcases heq with h | h
    · cases h
    · cases e with
      | bvar i =>
        exact ih₂ (Or.inl (inst_bvar_zero_eq_non_bvar h (fun _ h' ↦ by cases h')))
      | sort _ => simp only [VExpr.inst_sort] at h; cases h
      | const _ _ => simp only [VExpr.inst_const] at h; cases h
      | app _ _ => simp only [VExpr.inst_app] at h; cases h
      | lam _ _ => simp only [VExpr.inst_lam] at h; cases h
      | forallE α' β' =>
        simp only [VExpr.inst_forallE] at h
        injection h with hα hβ
        rcases ih₁ (Or.inl rfl) with ⟨hα', hβ'⟩
        rcases (VEnv.isType_iff).mp hα' with ⟨l₁, hl₁⟩
        rcases (VEnv.isType_iff).mp hβ' with ⟨l₂, hl₂⟩
        have hα_ty : E.IsDefEq n Γ (α'.inst e' 0) (α'.inst e' 0) (.sort l₁) := by
          have hsub := VEnv.IsDefEq.instN_zero hE ((VEnv.hasType_iff).mp hl₁)
            ((VEnv.hasType_iff).mpr he')
          simpa only [VExpr.inst_sort] using hsub
        have hβ_ty : E.IsDefEq n (α'.inst e' 0 :: Γ) (β'.inst e' 1) (β'.inst e' 1) (.sort l₂) := by
          have hsub := VEnv.IsDefEq.instN hE (.succ .zero) ((VEnv.hasType_iff).mp hl₂)
            ((VEnv.hasType_iff).mpr he')
          simpa only [VExpr.inst_sort] using hsub
        rw [hα] at hα_ty hβ_ty
        rw [hβ] at hβ_ty
        exact ⟨(VEnv.isType_iff).mpr ⟨l₁, (VEnv.hasType_iff).mpr hα_ty⟩,
               (VEnv.isType_iff).mpr ⟨l₂, (VEnv.hasType_iff).mpr hβ_ty⟩⟩
  | eta _ ih =>
    rcases heq with h | h
    · cases h
    · exact ih (Or.inl h)
  | proofIrrel _ _ _ _ ih₂ ih₃ =>
    rcases heq with h | h
    · exact ih₂ (Or.inl h)
    · exact ih₃ (Or.inl h)
  | @extra Γ df ls hdf hls _ =>
    have hside : ∃ α' β', (df.lhs = .forallE α' β' ∨ df.rhs = .forallE α' β') ∧
        α'.instL ls = α ∧ β'.instL ls = β := by
      rcases heq with h | h
      · cases hlhs : df.lhs with
        | forallE α' β' =>
          rw [hlhs, VExpr.instL_forallE] at h
          injection h with h1 h2
          exact ⟨α', β', Or.inl rfl, h1, h2⟩
        | bvar _ => rw [hlhs, VExpr.instL_bvar] at h; cases h
        | sort _ => rw [hlhs, VExpr.instL_sort] at h; cases h
        | const _ _ => rw [hlhs, VExpr.instL_const] at h; cases h
        | app _ _ => rw [hlhs, VExpr.instL_app] at h; cases h
        | lam _ _ => rw [hlhs, VExpr.instL_lam] at h; cases h
      · cases hrhs : df.rhs with
        | forallE α' β' =>
          rw [hrhs, VExpr.instL_forallE] at h
          injection h with h1 h2
          exact ⟨α', β', Or.inr rfl, h1, h2⟩
        | bvar _ => rw [hrhs, VExpr.instL_bvar] at h; cases h
        | sort _ => rw [hrhs, VExpr.instL_sort] at h; cases h
        | const _ _ => rw [hrhs, VExpr.instL_const] at h; cases h
        | app _ _ => rw [hrhs, VExpr.instL_app] at h; cases h
        | lam _ _ => rw [hrhs, VExpr.instL_lam] at h; cases h
    rcases hside with ⟨α', β', hlr, rfl, rfl⟩
    rcases hInv df α' β' hdf hlr with ⟨hα', hβ'⟩
    have hα'_cl : α'.ClosedN 0 := by
      rcases (VEnv.isType_iff).mp hα' with ⟨l, hl⟩
      exact (VEnv.IsDefEq.closedN hE .nil ((VEnv.hasType_iff).mp hl)).1
    have hβ'_cl : β'.ClosedN 1 := by
      rcases (VEnv.isType_iff).mp hβ' with ⟨l, hl⟩
      exact (VEnv.IsDefEq.closedN hE (.cons .nil hα'_cl) ((VEnv.hasType_iff).mp hl)).1
    have hα_cl : (α'.instL ls).ClosedN 0 := (VExpr.closedN_instL _ _ 0).mpr hα'_cl
    have hβ_cl : (β'.instL ls).ClosedN 1 := (VExpr.closedN_instL _ _ 1).mpr hβ'_cl
    have hα0 : E.IsType n [] (α'.instL ls) := VEnv.IsType.instL hα' hls
    have hβ0 : E.IsType n [α'.instL ls] (β'.instL ls) := VEnv.IsType.instL hβ' hls
    have hW0 : WeakN Γ.length 0 [] Γ := by
      simpa only [List.append_nil] using WeakN.append_left Γ []
    have hαG : E.IsType n Γ (α'.instL ls) := by
      have hw := VEnv.IsType.weakN hE hW0 hα0
      rwa [hα_cl.liftN_eq Γ.length (Nat.zero_le 0)] at hw
    have hβG : E.IsType n (α'.instL ls :: Γ) (β'.instL ls) := by
      have hw := VEnv.IsType.weakN hE (.succ hW0) hβ0
      rwa [hα_cl.liftN_eq Γ.length (Nat.zero_le 0),
           hβ_cl.liftN_eq Γ.length (Nat.le_refl 1)] at hw
    exact ⟨hαG, hβG⟩

private theorem ordered_envForallEInv {E : VEnv} (hE : E.Ordered) : EnvForallEInv E := by
  induction hE with
  | empty =>
    intro df _ _ hdf
    exact ((VEnv.empty_defeqs df).mp hdf).elim
  | @const E c ci _ hnone _ ih =>
    intro df α β hdf hlr
    have hLE := VEnv.le_addConst ci hnone
    rcases ih df α β ((VEnv.addConst_defeqs E c ci df).mp hdf) hlr with ⟨h1, h2⟩
    exact ⟨VEnv.IsType.mono hLE h1, VEnv.IsType.mono hLE h2⟩
  | @block E c _ hnone ih =>
    intro df α β hdf hlr
    have hLE := VEnv.le_blockConst hnone
    rcases ih df α β ((VEnv.blockConst_defeqs E c df).mp hdf) hlr with ⟨h1, h2⟩
    exact ⟨VEnv.IsType.mono hLE h1, VEnv.IsType.mono hLE h2⟩
  | @defeq E df hE' hl hr ih =>
    intro d α β hd hlr
    have hLE := VEnv.le_addDefEq E df
    rcases (VEnv.addDefEq_defeqs_iff E df d).mp hd with hd' | rfl
    · rcases ih d α β hd' hlr with ⟨h1, h2⟩
      exact ⟨VEnv.IsType.mono hLE h1, VEnv.IsType.mono hLE h2⟩
    · rcases hlr with hlhs | hrhs
      · rcases isDefEq_forallE_inv_aux hE' ih ((VEnv.hasType_iff).mp hl) (Or.inl hlhs) with
          ⟨h1, h2⟩
        exact ⟨VEnv.IsType.mono hLE h1, VEnv.IsType.mono hLE h2⟩
      · rcases isDefEq_forallE_inv_aux hE' ih ((VEnv.hasType_iff).mp hr) (Or.inl hrhs) with
          ⟨h1, h2⟩
        exact ⟨VEnv.IsType.mono hLE h1, VEnv.IsType.mono hLE h2⟩

/-- **Lemma 2.3** (`lem:forallE_inv`, `HasType.forallE_inv`, `main.tex:249-259`): if
`Γ ⊢ (∀ x : α. β) : γ` in an ordered environment, then `Γ ⊢ α type` and `Γ, x : α ⊢ β type`. -/
theorem VEnv.HasType.forallE_inv {E : VEnv} {n : ℕ} {Γ : List VExpr} {α β γ : VExpr}
    (hE : E.Ordered) (h : E.HasType n Γ (.forallE α β) γ) :
    E.IsType n Γ α ∧ E.IsType n (α :: Γ) β :=
  isDefEq_forallE_inv_aux hE (ordered_envForallEInv hE) ((VEnv.hasType_iff).mp h) (Or.inl rfl)

/-- Corollary in **Lemma 2.3** (`main.tex:250`): if `Γ ⊢ (∀ x : α. β) : γ` in an ordered
environment, then `Γ ⊢ (∀ x : α. β) type`. -/
theorem VEnv.HasType.forallE_isType {E : VEnv} {n : ℕ} {Γ : List VExpr} {α β γ : VExpr}
    (hE : E.Ordered) (h : E.HasType n Γ (.forallE α β) γ) :
    E.IsType n Γ (.forallE α β) := by
  rcases VEnv.HasType.forallE_inv hE h with ⟨hα, hβ⟩
  rcases (VEnv.isType_iff).mp hα with ⟨l₁, hl₁⟩
  rcases (VEnv.isType_iff).mp hβ with ⟨l₂, hl₂⟩
  exact (VEnv.isType_iff).mpr
    ⟨.imax l₁ l₂, (VEnv.hasType_iff).mpr
      (.forallEDF ((VEnv.hasType_iff).mp hl₁) ((VEnv.hasType_iff).mp hl₂))⟩

/-! ### Lemma 2.4: Inversion for `sort` (`lem:sort_inv`, `main.tex:261-266`) -/

private theorem isDefEq_sort_inv_aux {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ γ : VExpr}
    {l : VLevel} (h : E.IsDefEq n Γ e₁ e₂ γ)
    (heq : e₁ = .sort l ∨ e₂ = .sort l) : l.WF n := by
  induction h generalizing l with
  | bvar => rcases heq with h | h <;> cases h
  | symm _ ih => exact ih heq.symm
  | trans _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · exact ih₁ (Or.inl h)
    · exact ih₂ (Or.inr h)
  | sortDF h₁ h₂ _ =>
    rcases heq with h | h
    · injection h with hl; subst hl; exact h₁
    · injection h with hl; subst hl; exact h₂
  | constDF => rcases heq with h | h <;> cases h
  | lamDF => rcases heq with h | h <;> cases h
  | forallEDF => rcases heq with h | h <;> cases h
  | appDF => rcases heq with h | h <;> cases h
  | defeqDF _ _ _ ih => exact ih heq
  | @beta _ _ e e' _ _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · cases h
    · cases e with
      | bvar i =>
        exact ih₂ (Or.inl (inst_bvar_zero_eq_non_bvar h (fun _ h' ↦ by cases h')))
      | sort u =>
        simp only [VExpr.inst_sort] at h
        injection h with hu
        subst hu
        exact ih₁ (Or.inl rfl)
      | const _ _ => simp only [VExpr.inst_const] at h; cases h
      | app _ _ => simp only [VExpr.inst_app] at h; cases h
      | lam _ _ => simp only [VExpr.inst_lam] at h; cases h
      | forallE _ _ => simp only [VExpr.inst_forallE] at h; cases h
  | eta _ ih =>
    rcases heq with h | h
    · cases h
    · exact ih (Or.inl h)
  | proofIrrel _ _ _ _ ih₂ ih₃ =>
    rcases heq with h | h
    · exact ih₂ (Or.inl h)
    · exact ih₃ (Or.inl h)
  | @extra _ df ls _ hls _ =>
    rcases heq with h | h
    · cases hlhs : df.lhs with
      | sort u =>
        rw [hlhs, VExpr.instL_sort] at h
        injection h with hu
        subst hu
        exact VLevel.wf_inst hls
      | bvar _ => rw [hlhs, VExpr.instL_bvar] at h; cases h
      | const _ _ => rw [hlhs, VExpr.instL_const] at h; cases h
      | app _ _ => rw [hlhs, VExpr.instL_app] at h; cases h
      | lam _ _ => rw [hlhs, VExpr.instL_lam] at h; cases h
      | forallE _ _ => rw [hlhs, VExpr.instL_forallE] at h; cases h
    · cases hrhs : df.rhs with
      | sort u =>
        rw [hrhs, VExpr.instL_sort] at h
        injection h with hu
        subst hu
        exact VLevel.wf_inst hls
      | bvar _ => rw [hrhs, VExpr.instL_bvar] at h; cases h
      | const _ _ => rw [hrhs, VExpr.instL_const] at h; cases h
      | app _ _ => rw [hrhs, VExpr.instL_app] at h; cases h
      | lam _ _ => rw [hrhs, VExpr.instL_lam] at h; cases h
      | forallE _ _ => rw [hrhs, VExpr.instL_forallE] at h; cases h

/-- **Lemma 2.4** (`lem:sort_inv`, `HasType.sort_inv`, `main.tex:261-266`): if `Γ ⊢_{E,n} U_l : γ`,
then `n ⊢ l ok`. -/
theorem VEnv.HasType.sort_inv {E : VEnv} {n : ℕ} {Γ : List VExpr} {l : VLevel} {γ : VExpr}
    (h : E.HasType n Γ (.sort l) γ) : l.WF n :=
  isDefEq_sort_inv_aux ((VEnv.hasType_iff).mp h) (Or.inl rfl)

/-- Corollary in **Lemma 2.4** (`main.tex:262`): if `Γ ⊢_{E,n} U_l : γ`, then
`Γ ⊢_{E,n} U_l : U_{S l}`. -/
theorem VEnv.HasType.sort_self {E : VEnv} {n : ℕ} {Γ : List VExpr} {l : VLevel} {γ : VExpr}
    (h : E.HasType n Γ (.sort l) γ) :
    E.HasType n Γ (.sort l) (.sort (.succ l)) :=
  have hl := VEnv.HasType.sort_inv h
  (VEnv.hasType_iff).mpr (.sortDF hl hl (VLevel.Equiv.refl l))

/-! ### Theorem 2.5: Regularity / Type-hood (`thm:isType`, `main.tex:268-277`) -/

private def EnvIsType (E : VEnv) : Prop :=
  (∀ c ci, E.constants c = some (some ci) → E.IsType ci.uvars [] ci.type) ∧
  (∀ df, df ∈ E.defeqs → E.IsType df.uvars [] df.type)

private theorem lookup_isType {E : VEnv} {n : ℕ} {Γ : List VExpr} {i : ℕ} {A : VExpr}
    (hE : E.Ordered) (hΓ : E.OnCtx n Γ) (hL : Lookup Γ i A) : E.IsType n Γ A := by
  induction hL with
  | zero =>
    cases hΓ with
    | cons _ hA => exact VEnv.IsType.weakN hE (.step .id) hA
  | succ _ ih =>
    cases hΓ with
    | cons hΓ' _ => exact VEnv.IsType.weakN hE (.step .id) (ih hΓ')

private theorem isDefEq_isType_aux {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ α : VExpr}
    (hE : E.Ordered) (hET : EnvIsType E) (hΓ : E.OnCtx n Γ) (h : E.IsDefEq n Γ e₁ e₂ α) :
    E.IsType n Γ α := by
  induction h with
  | bvar hL =>
    exact lookup_isType hE hΓ hL
  | symm _ ih =>
    exact ih hΓ
  | trans _ _ ih₁ _ =>
    exact ih₁ hΓ
  | @sortDF _ l₁ _ h₁ _ _ =>
    have hs : l₁.succ.WF n := (VLevel.wf_succ n l₁).mpr h₁
    exact (VEnv.isType_iff).mpr
      ⟨.succ (.succ l₁), (VEnv.hasType_iff).mpr (.sortDF hs hs (VLevel.Equiv.refl _))⟩
  | @constDF Γ c ci ls₁ _ hc h₁ _ _ _ =>
    have hty := hET.1 c ci hc
    have hcl : (ci.type.instL ls₁).ClosedN 0 :=
      (VExpr.closedN_instL _ _ 0).mpr (hE.const_closedN hc)
    have hty1 : E.IsType n [] (ci.type.instL ls₁) := VEnv.IsType.instL hty h₁
    have hW : WeakN Γ.length 0 [] Γ := by
      simpa only [List.append_nil] using WeakN.append_left Γ []
    have hw := VEnv.IsType.weakN hE hW hty1
    rwa [hcl.liftN_eq Γ.length (Nat.zero_le 0)] at hw
  | @lamDF Γ A _ _ _ B l hA _ _ ih₂ =>
    have hA_ty : E.IsType n Γ A := (VEnv.isType_iff).mpr ⟨l, hA.hasType_left⟩
    have hB_ty : E.IsType n (A :: Γ) B := ih₂ (.cons hΓ hA_ty)
    rcases (VEnv.isType_iff).mp hB_ty with ⟨l₂, hl₂⟩
    exact (VEnv.isType_iff).mpr
      ⟨.imax l l₂, (VEnv.hasType_iff).mpr
        (.forallEDF ((VEnv.hasType_iff).mp hA.hasType_left) ((VEnv.hasType_iff).mp hl₂))⟩
  | @forallEDF Γ A _ _ _ l₁ l₂ hA _ ih₁ ih₂ =>
    have hA_ty : E.IsType n Γ A := (VEnv.isType_iff).mpr ⟨l₁, hA.hasType_left⟩
    rcases (VEnv.isType_iff).mp (ih₁ hΓ) with ⟨_, hu₁⟩
    rcases (VEnv.isType_iff).mp (ih₂ (.cons hΓ hA_ty)) with ⟨_, hu₂⟩
    have hl₁ : l₁.WF n := VEnv.HasType.sort_inv hu₁
    have hl₂ : l₂.WF n := VEnv.HasType.sort_inv hu₂
    have himax : (VLevel.imax l₁ l₂).WF n := hl₁.imax hl₂
    exact (VEnv.isType_iff).mpr
      ⟨.succ (.imax l₁ l₂), (VEnv.hasType_iff).mpr (.sortDF himax himax (VLevel.Equiv.refl _))⟩
  | @appDF Γ _ _ a₁ _ A B _ ha ih₁ _ =>
    rcases (VEnv.isType_iff).mp (ih₁ hΓ) with ⟨l, hAB⟩
    have hB_ty : E.IsType n (A :: Γ) B := (VEnv.HasType.forallE_inv hE hAB).2
    rcases (VEnv.isType_iff).mp hB_ty with ⟨l₂, hl₂⟩
    have hsub := VEnv.IsDefEq.instN_zero hE ((VEnv.hasType_iff).mp hl₂) ha.hasType_left
    simp only [VExpr.inst_sort] at hsub
    exact (VEnv.isType_iff).mpr ⟨l₂, (VEnv.hasType_iff).mpr hsub⟩
  | @defeqDF Γ _ B _ _ l hAB _ _ _ =>
    exact (VEnv.isType_iff).mpr ⟨l, hAB.hasType_right⟩
  | @beta Γ A _ e' B _ he' ih₁ ih₂ =>
    have hA_ty : E.IsType n Γ A := ih₂ hΓ
    have hB_ty : E.IsType n (A :: Γ) B := ih₁ (.cons hΓ hA_ty)
    rcases (VEnv.isType_iff).mp hB_ty with ⟨l, hl⟩
    have hsub := VEnv.IsDefEq.instN_zero hE ((VEnv.hasType_iff).mp hl) ((VEnv.hasType_iff).mpr he')
    simp only [VExpr.inst_sort] at hsub
    exact (VEnv.isType_iff).mpr ⟨l, (VEnv.hasType_iff).mpr hsub⟩
  | eta _ ih =>
    exact ih hΓ
  | proofIrrel hp _ _ _ _ _ =>
    exact (VEnv.isType_iff).mpr ⟨.zero, (VEnv.hasType_iff).mpr hp⟩
  | @extra Γ df ls hdf hls _ =>
    have hty := hET.2 df hdf
    have hcl : (df.type.instL ls).ClosedN 0 :=
      (VExpr.closedN_instL _ _ 0).mpr (hE.defeq_closedN hdf).2.2
    have hty1 : E.IsType n [] (df.type.instL ls) := VEnv.IsType.instL hty hls
    have hW : WeakN Γ.length 0 [] Γ := by
      simpa only [List.append_nil] using WeakN.append_left Γ []
    have hw := VEnv.IsType.weakN hE hW hty1
    rwa [hcl.liftN_eq Γ.length (Nat.zero_le 0)] at hw

private theorem ordered_envIsType {E : VEnv} (hE : E.Ordered) : EnvIsType E := by
  induction hE with
  | empty =>
    refine ⟨fun _ _ h ↦ ?_, fun df hdf ↦ ?_⟩
    · rw [VEnv.empty_constants] at h; cases h
    · exact ((VEnv.empty_defeqs df).mp hdf).elim
  | @const E c ci _ hnone hty ih =>
    have hLE := VEnv.le_addConst ci hnone
    refine ⟨fun name val hval ↦ ?_,
            fun df hdf ↦ VEnv.IsType.mono hLE (ih.2 df ((VEnv.addConst_defeqs E c ci df).mp hdf))⟩
    by_cases hne : name = c
    · subst hne
      rw [VEnv.addConst_constants_self] at hval
      injection hval with hval'
      injection hval' with hci
      subst hci
      exact VEnv.IsType.mono hLE hty
    · rw [VEnv.addConst_constants_ne E ci hne] at hval
      exact VEnv.IsType.mono hLE (ih.1 name val hval)
  | @block E c _ hnone ih =>
    have hLE := VEnv.le_blockConst hnone
    refine ⟨fun name val hval ↦ ?_,
            fun df hdf ↦ VEnv.IsType.mono hLE (ih.2 df ((VEnv.blockConst_defeqs E c df).mp hdf))⟩
    by_cases hne : name = c
    · subst hne
      rw [VEnv.blockConst_constants_self] at hval
      cases hval
    · rw [VEnv.blockConst_constants_ne E hne] at hval
      exact VEnv.IsType.mono hLE (ih.1 name val hval)
  | @defeq E df hE' hl _ ih =>
    have hLE := VEnv.le_addDefEq E df
    refine ⟨fun name val hval ↦
              VEnv.IsType.mono hLE (ih.1 name val ((VEnv.addDefEq_constants E df name) ▸ hval)),
            ?_⟩
    intro d hd
    rcases (VEnv.addDefEq_defeqs_iff E df d).mp hd with hd' | rfl
    · exact VEnv.IsType.mono hLE (ih.2 d hd')
    · exact VEnv.IsType.mono hLE (isDefEq_isType_aux hE' ih .nil ((VEnv.hasType_iff).mp hl))

/-- **Theorem 2.5** (`thm:isType`, `IsDefEq.isType`, `main.tex:268-277`): if `⊢ Γ ok` and
`Γ ⊢ e₁ ≡ e₂ : α` in an ordered environment, then `Γ ⊢ α type`. -/
theorem VEnv.IsDefEq.isType {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ α : VExpr}
    (hE : E.Ordered) (hΓ : E.OnCtx n Γ) (h : E.IsDefEq n Γ e₁ e₂ α) :
    E.IsType n Γ α :=
  isDefEq_isType_aux hE (ordered_envIsType hE) hΓ h

/-- **Theorem 2.5** (`thm:isType`, typing form, `main.tex:269`): if `⊢ Γ ok` and `Γ ⊢ e : α`
in an ordered environment, then `Γ ⊢ α type`. -/
theorem VEnv.HasType.isType {E : VEnv} {n : ℕ} {Γ : List VExpr} {e α : VExpr}
    (hE : E.Ordered) (hΓ : E.OnCtx n Γ) (h : E.HasType n Γ e α) :
    E.IsType n Γ α :=
  VEnv.IsDefEq.isType hE hΓ ((VEnv.hasType_iff).mp h)

/-- Every well-formed context `⊢ Γ ok` in an ordered environment is closed (`CtxClosed Γ`). -/
theorem VEnv.OnCtx.ctxClosed {E : VEnv} {n : ℕ} {Γ : List VExpr}
    (hE : E.Ordered) (hΓ : E.OnCtx n Γ) : CtxClosed Γ := by
  induction hΓ with
  | nil => exact .nil
  | cons _ hA ih =>
    rcases (VEnv.isType_iff).mp hA with ⟨_, hl⟩
    exact .cons ih (VEnv.IsDefEq.closedN hE ih ((VEnv.hasType_iff).mp hl)).1

/-! ### Lemma 2.6: Substitution Congruence (`lem:instDF`, `main.tex:279-294`) -/

private theorem instDF_aux {E : VEnv} {n : ℕ} {Γ : List VExpr} {α f f' β a a' : VExpr}
    {l : VLevel} (hα : E.IsType n Γ α)
    (hβ : E.IsDefEq n Γ (β.inst a 0) (β.inst a' 0) (.sort l))
    (hf : E.IsDefEq n (α :: Γ) f f' β) (ha : E.IsDefEq n Γ a a' α) :
    E.IsDefEq n Γ (f.inst a 0) (f'.inst a' 0) (β.inst a 0) := by
  rcases (VEnv.isType_iff).mp hα with ⟨l₀, hl₀⟩
  have h1 : E.IsDefEq n Γ (f.inst a 0) (.app (.lam α f) a) (β.inst a 0) :=
    (VEnv.IsDefEq.beta ((VEnv.hasType_iff).mp hf.hasType_left)
      ((VEnv.hasType_iff).mp ha.hasType_left)).symm
  have h2 : E.IsDefEq n Γ (.app (.lam α f) a) (.app (.lam α f') a') (β.inst a 0) :=
    .appDF (.lamDF ((VEnv.hasType_iff).mp hl₀) hf) ha
  have h3 : E.IsDefEq n Γ (.app (.lam α f') a') (f'.inst a' 0) (β.inst a 0) :=
    .defeqDF hβ.symm
      (.beta ((VEnv.hasType_iff).mp hf.hasType_right) ((VEnv.hasType_iff).mp ha.hasType_right))
  exact (h1.trans h2).trans h3

/-- **Lemma 2.6** (`lem:instDF`, `IsDefEq.instDF`, `main.tex:279-294`): if `⊢ Γ ok`,
`Γ, x : α ⊢ f ≡ f' : β`, and `Γ ⊢ a ≡ a' : α` in an ordered environment, then
`Γ ⊢ f[x ↦ a] ≡ f'[x ↦ a'] : β[x ↦ a]`.

Note: the proof in `main.tex:283` explicitly applies Theorem 2.5 (`thm:isType`), which requires
context well-formedness `E.OnCtx n Γ`. See `instDF_fails_without_ctxWF` below for a counterexample
showing that `E.OnCtx n Γ` cannot be omitted. -/
theorem VEnv.IsDefEq.instDF {E : VEnv} {n : ℕ} {Γ : List VExpr} {α f f' β a a' : VExpr}
    (hE : E.Ordered) (hΓ : E.OnCtx n Γ)
    (hf : E.IsDefEq n (α :: Γ) f f' β) (ha : E.IsDefEq n Γ a a' α) :
    E.IsDefEq n Γ (f.inst a 0) (f'.inst a' 0) (β.inst a 0) := by
  have hα : E.IsType n Γ α := VEnv.IsDefEq.isType hE hΓ ha
  have hβ_ty : E.IsType n (α :: Γ) β := VEnv.IsDefEq.isType hE (.cons hΓ hα) hf
  rcases (VEnv.isType_iff).mp hβ_ty with ⟨l, hl⟩
  have hsort_ty : E.IsType n (α :: Γ) (.sort l) := VEnv.HasType.isType hE (.cons hΓ hα) hl
  rcases (VEnv.isType_iff).mp hsort_ty with ⟨_, hu⟩
  have hlwf : l.WF n := VEnv.HasType.sort_inv hu
  have hsort_refl : E.IsDefEq n Γ ((VExpr.sort l).inst a 0) ((VExpr.sort l).inst a' 0)
      (.sort (.succ l)) := by
    simp only [VExpr.inst_sort]
    exact .sortDF hlwf hlwf (VLevel.Equiv.refl l)
  have hβ_eq : E.IsDefEq n Γ (β.inst a 0) (β.inst a' 0) (.sort l) := by
    have hstep := instDF_aux hα hsort_refl ((VEnv.hasType_iff).mp hl) ha
    simpa only [VExpr.inst_sort] using hstep
  exact instDF_aux hα hβ_eq hf ha

/-! ### Counterexample: Lemma 2.6 fails without `E.OnCtx n Γ` -/

/-- Auxiliary closedness predicate ignoring lambda binder domains (preserved unconditionally by all
rules of `VEnv.empty.IsDefEq`, even in ill-typed contexts). -/
private def HeadOk (m : ℕ) : VExpr → Prop
  | .bvar i => i < m
  | .sort _ => True
  | .const _ _ => True
  | .app f a => HeadOk m f ∧ HeadOk m a
  | .lam _ e => HeadOk (m + 1) e
  | .forallE A B => HeadOk m A ∧ HeadOk (m + 1) B

private theorem headOk_mono {m m' : ℕ} {e : VExpr} (h : HeadOk m e) (hle : m ≤ m') :
    HeadOk m' e := by
  induction e generalizing m m' with
  | bvar i => exact Nat.lt_of_lt_of_le h hle
  | sort _ => exact trivial
  | const _ _ => exact trivial
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩
  | lam _ _ _ ihe => exact ihe h (Nat.add_le_add_right hle 1)
  | forallE A B ihA ihB => exact ⟨ihA h.1 hle, ihB h.2 (Nat.add_le_add_right hle 1)⟩

private theorem headOk_liftN {m n k : ℕ} {e : VExpr} (h : HeadOk m e) :
    HeadOk (m + n) (e.liftN n k) := by
  induction e generalizing m k with
  | bvar i =>
    have hi : i < m := h
    simp only [VExpr.liftN_bvar]
    split
    · change i < m + n; omega
    · change i + n < m + n; omega
  | sort _ => simp only [VExpr.liftN_sort]; exact trivial
  | const _ _ => simp only [VExpr.liftN_const]; exact trivial
  | app f a ihf iha => simp only [VExpr.liftN_app]; exact ⟨ihf h.1, iha h.2⟩
  | lam _ e _ ihe =>
    simp only [VExpr.liftN_lam]
    change HeadOk (m + n + 1) (e.liftN n (k + 1))
    rw [show m + n + 1 = m + 1 + n by omega]
    exact ihe h
  | forallE A B ihA ihB =>
    simp only [VExpr.liftN_forallE]
    refine ⟨ihA h.1, ?_⟩
    rw [show m + n + 1 = m + 1 + n by omega]
    exact ihB h.2

private theorem headOk_lift_inv {m k : ℕ} {e : VExpr}
    (h : HeadOk (m + 1) (e.liftN 1 k)) (hk : k ≤ m) : HeadOk m e := by
  induction e generalizing m k with
  | bvar i =>
    simp only [VExpr.liftN_bvar] at h
    by_cases hi : i < k
    · change i < m; omega
    · simp only [hi, ↓reduceIte] at h
      have h' : i + 1 < m + 1 := h
      change i < m; omega
  | sort _ => exact trivial
  | const _ _ => exact trivial
  | app f a ihf iha =>
    simp only [VExpr.liftN_app] at h
    exact ⟨ihf h.1 hk, iha h.2 hk⟩
  | lam _ _ _ ihe =>
    simp only [VExpr.liftN_lam] at h
    exact ihe h (Nat.add_le_add_right hk 1)
  | forallE A B ihA ihB =>
    simp only [VExpr.liftN_forallE] at h
    exact ⟨ihA h.1 hk, ihB h.2 (Nat.add_le_add_right hk 1)⟩

private theorem headOk_inst {m k : ℕ} {e e₀ : VExpr}
    (he : HeadOk (m + 1) e) (he₀ : HeadOk (m - k) e₀) (hk : k ≤ m) :
    HeadOk m (e.inst e₀ k) := by
  induction e generalizing m k with
  | bvar i =>
    have hi : i < m + 1 := he
    simp only [VExpr.inst_bvar]
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte]; change i < m; omega
    · by_cases h2 : i = k
      · subst h2
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hl := headOk_liftN (n := i) (k := 0) he₀
        rwa [show m - i + i = m by omega] at hl
      · simp only [h1, h2, ↓reduceIte]; change i - 1 < m; omega
  | sort _ => simp only [VExpr.inst_sort]; exact trivial
  | const _ _ => simp only [VExpr.inst_const]; exact trivial
  | app f a ihf iha => simp only [VExpr.inst_app]; exact ⟨ihf he.1 he₀ hk, iha he.2 he₀ hk⟩
  | lam _ _ _ ihe =>
    simp only [VExpr.inst_lam]
    refine ihe he ?_ (Nat.add_le_add_right hk 1)
    rwa [show m + 1 - (k + 1) = m - k by omega]
  | forallE A B ihA ihB =>
    simp only [VExpr.inst_forallE]
    refine ⟨ihA he.1 he₀ hk, ihB he.2 ?_ (Nat.add_le_add_right hk 1)⟩
    rwa [show m + 1 - (k + 1) = m - k by omega]

private theorem empty_isDefEq_headOk {n : ℕ} {Δ : List VExpr} {e₁ e₂ ty : VExpr}
    (h : VEnv.empty.IsDefEq n Δ e₁ e₂ ty) :
    HeadOk Δ.length e₁ ∧ HeadOk Δ.length e₂ := by
  induction h with
  | bvar hL => exact ⟨hL.lt_length, hL.lt_length⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF => exact ⟨trivial, trivial⟩
  | constDF hc => rw [VEnv.empty_constants] at hc; cases hc
  | lamDF _ _ _ ih₂ => exact ⟨ih₂.1, ih₂.2⟩
  | forallEDF _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | appDF _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | defeqDF _ _ _ ih₂ => exact ih₂
  | beta _ _ ih₁ ih₂ =>
    refine ⟨⟨ih₁.1, ih₂.1⟩, ?_⟩
    exact headOk_inst ih₁.1 (by simpa only [Nat.sub_zero] using ih₂.1) (Nat.zero_le _)
  | eta _ ih =>
    exact ⟨⟨headOk_liftN ih.1, Nat.zero_lt_succ _⟩, ih.1⟩
  | proofIrrel _ _ _ _ ih₂ ih₃ => exact ⟨ih₂.1, ih₃.1⟩
  | extra hdf => exact ((VEnv.empty_defeqs _).mp hdf).elim

private theorem lift_ne_bvar_zero (e : VExpr) : e.lift ≠ .bvar 0 := by
  cases e with
  | bvar i =>
    simp only [VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte]
    intro h
    injection h with hi
    omega
  | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ =>
    simp only [VExpr.liftN_sort, VExpr.liftN_const, VExpr.liftN_app, VExpr.liftN_lam,
      VExpr.liftN_forallE]
    intro h
    cases h

private theorem inst_one_eq_bvar_zero {e e' : VExpr} (h : e.inst e' 1 = .bvar 0) :
    e = .bvar 0 := by
  cases e with
  | bvar i =>
    cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero =>
        simp only [VExpr.inst_bvar, Nat.lt_irrefl, ↓reduceIte] at h
        exact (lift_ne_bvar_zero e' h).elim
      | succ k =>
        simp only [VExpr.inst_bvar] at h
        have h1 : ¬ (k + 2 < 1) := by omega
        have h2 : ¬ (k + 2 = 1) := by omega
        simp only [h1, h2, ↓reduceIte] at h
        injection h with hi
        omega
  | sort _ => simp only [VExpr.inst_sort] at h; cases h
  | const _ _ => simp only [VExpr.inst_const] at h; cases h
  | app _ _ => simp only [VExpr.inst_app] at h; cases h
  | lam _ _ => simp only [VExpr.inst_lam] at h; cases h
  | forallE _ _ => simp only [VExpr.inst_forallE] at h; cases h

private theorem empty_lam_bvar0_inv {n : ℕ} {Δ : List VExpr} {e₁ e₂ γ D : VExpr}
    (h : VEnv.empty.IsDefEq n Δ e₁ e₂ γ)
    (heq : e₁ = .lam D (.bvar 0) ∨ e₂ = .lam D (.bvar 0)) :
    VEnv.empty.IsType n Δ D := by
  induction h generalizing D with
  | bvar | sortDF | forallEDF | appDF => rcases heq with h | h <;> cases h
  | constDF hc => rw [VEnv.empty_constants] at hc; cases hc
  | extra hdf => exact ((VEnv.empty_defeqs _).mp hdf).elim
  | symm _ ih => exact ih heq.symm
  | trans _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · exact ih₁ (Or.inl h)
    · exact ih₂ (Or.inr h)
  | defeqDF _ _ _ ih => exact ih heq
  | @lamDF _ A A' _ _ _ l hA _ _ _ =>
    rcases heq with h | h
    · injection h with hD _; subst hD
      exact (VEnv.isType_iff).mpr ⟨l, hA.hasType_left⟩
    · injection h with hD _; subst hD
      exact (VEnv.isType_iff).mpr ⟨l, hA.hasType_right⟩
  | @beta _ _ e e' _ _ he' ih₁ ih₂ =>
    rcases heq with h | h
    · cases h
    · cases e with
      | bvar i =>
        exact ih₂ (Or.inl (inst_bvar_zero_eq_non_bvar h (fun _ h' ↦ by cases h')))
      | lam D' body' =>
        simp only [VExpr.inst_lam] at h
        injection h with hD hbody
        have hb0 : body' = .bvar 0 := inst_one_eq_bvar_zero hbody
        subst hb0
        rcases (VEnv.isType_iff).mp (ih₁ (Or.inl rfl)) with ⟨l, hl⟩
        have hsub := VEnv.IsDefEq.instN_zero .empty ((VEnv.hasType_iff).mp hl)
          ((VEnv.hasType_iff).mpr he')
        simp only [VExpr.inst_sort] at hsub
        rw [hD] at hsub
        exact (VEnv.isType_iff).mpr ⟨l, (VEnv.hasType_iff).mpr hsub⟩
      | sort _ => simp only [VExpr.inst_sort] at h; cases h
      | const _ _ => simp only [VExpr.inst_const] at h; cases h
      | app _ _ => simp only [VExpr.inst_app] at h; cases h
      | forallE _ _ => simp only [VExpr.inst_forallE] at h; cases h
  | eta _ ih =>
    rcases heq with h | h
    · injection h with _ hbody; cases hbody
    · exact ih (Or.inl h)
  | proofIrrel _ _ _ _ ih₂ ih₃ =>
    rcases heq with h | h
    · exact ih₂ (Or.inl h)
    · exact ih₃ (Or.inl h)

private theorem empty_bvar_type_of_not_headOk {n i : ℕ} {Δ : List VExpr} {e₁ e₂ B T : VExpr}
    (h : VEnv.empty.IsDefEq n Δ e₁ e₂ B) (heq : e₁ = .bvar i ∨ e₂ = .bvar i)
    (hL : Lookup Δ i T) (hbad : ¬ HeadOk (50 + Δ.length) T) : B = T := by
  induction h generalizing i T with
  | bvar hL' =>
    rcases heq with h | h <;> (injection h with hi; subst hi; exact hL'.unique hL)
  | symm _ ih => exact ih heq.symm hL hbad
  | trans _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · exact ih₁ (Or.inl h) hL hbad
    · exact ih₂ (Or.inr h) hL hbad
  | sortDF | lamDF | forallEDF | appDF => rcases heq with h | h <;> cases h
  | constDF hc => rw [VEnv.empty_constants] at hc; cases hc
  | extra hdf => exact ((VEnv.empty_defeqs _).mp hdf).elim
  | defeqDF hty _ _ ih =>
    have hEq := ih heq hL hbad
    subst hEq
    have hok := (empty_isDefEq_headOk hty).1
    exact (hbad (headOk_mono hok (by omega))).elim
  | @beta Δ A e e' C _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · cases h
    · cases e with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero] at h
          have hA : A = T := ih₂ (Or.inl h) hL hbad
          rcases hA with rfl
          have hbad' : ¬ HeadOk (50 + (A :: Δ).length) A.lift := by
            intro hok
            exact hbad (headOk_lift_inv hok (by omega))
          have hC : C = A.lift := ih₁ (Or.inl rfl) .zero hbad'
          subst hC
          exact VExpr.inst_liftN_one A e' 0
        | succ k =>
          simp only [VExpr.inst_bvar, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel] at h
          injection h with hk
          subst hk
          have hbad' : ¬ HeadOk (50 + (A :: Δ).length) T.lift := by
            intro hok
            exact hbad (headOk_lift_inv hok (by omega))
          have hC : C = T.lift := ih₁ (Or.inl rfl) (.succ hL) hbad'
          subst hC
          exact VExpr.inst_liftN_one T e' 0
      | sort _ => simp only [VExpr.inst_sort] at h; cases h
      | const _ _ => simp only [VExpr.inst_const] at h; cases h
      | app _ _ => simp only [VExpr.inst_app] at h; cases h
      | lam _ _ => simp only [VExpr.inst_lam] at h; cases h
      | forallE _ _ => simp only [VExpr.inst_forallE] at h; cases h
  | eta _ ih =>
    rcases heq with h | h
    · cases h
    · exact ih (Or.inl h) hL hbad
  | @proofIrrel _ p _ _ hp _ _ _ ih₂ ih₃ =>
    have hEq : p = T := by
      rcases heq with h | h
      · exact ih₂ (Or.inl h) hL hbad
      · exact ih₃ (Or.inl h) hL hbad
    subst hEq
    have hok := (empty_isDefEq_headOk hp).1
    exact (hbad (headOk_mono hok (by omega))).elim

private theorem empty_app_lam_bvar0_type_of_not_headOk {n : ℕ} {Δ : List VExpr}
    {e₁ e₂ ty D arg : VExpr} (h : VEnv.empty.IsDefEq n Δ e₁ e₂ ty)
    (heq : e₁ = .app (.lam D (.bvar 0)) arg ∨ e₂ = .app (.lam D (.bvar 0)) arg)
    (hbad : ¬ HeadOk (50 + Δ.length) D) : ty = D := by
  induction h generalizing D arg with
  | bvar | sortDF | lamDF | forallEDF => rcases heq with h | h <;> cases h
  | constDF hc => rw [VEnv.empty_constants] at hc; cases hc
  | extra hdf => exact ((VEnv.empty_defeqs _).mp hdf).elim
  | symm _ ih => exact ih heq.symm hbad
  | trans _ _ ih₁ ih₂ =>
    rcases heq with h | h
    · exact ih₁ (Or.inl h) hbad
    · exact ih₂ (Or.inr h) hbad
  | @appDF Δ' _ _ _ _ _ _ hf _ _ _ =>
    have hD : VEnv.empty.IsType n Δ' D := by
      rcases heq with h | h
      · injection h with hlam _; exact empty_lam_bvar0_inv hf (Or.inl hlam)
      · injection h with hlam _; exact empty_lam_bvar0_inv hf (Or.inr hlam)
    rcases (VEnv.isType_iff).mp hD with ⟨_, hl⟩
    have hok := (empty_isDefEq_headOk ((VEnv.hasType_iff).mp hl)).1
    exact (hbad (headOk_mono hok (by omega))).elim
  | defeqDF hty _ _ ih =>
    have hEq := ih heq hbad
    subst hEq
    have hok := (empty_isDefEq_headOk hty).1
    exact (hbad (headOk_mono hok (by omega))).elim
  | @beta Δ A e e' C he he' ih₁ ih₂ =>
    rcases heq with h | h
    · injection h with hlam _
      injection hlam with hA he0
      rcases hA with rfl
      subst he0
      have hbad' : ¬ HeadOk (50 + (A :: Δ).length) A.lift := by
        intro hok
        exact hbad (headOk_lift_inv hok (by omega))
      have hC : C = A.lift := empty_bvar_type_of_not_headOk he (Or.inl rfl) .zero hbad'
      subst hC
      exact VExpr.inst_liftN_one A e' 0
    · cases e with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero] at h
          have hA : A = D := ih₂ (Or.inl h) hbad
          rcases hA with rfl
          have hbad' : ¬ HeadOk (50 + (A :: Δ).length) A.lift := by
            intro hok
            exact hbad (headOk_lift_inv hok (by omega))
          have hC : C = A.lift := empty_bvar_type_of_not_headOk he (Or.inl rfl) .zero hbad'
          subst hC
          exact VExpr.inst_liftN_one A e' 0
        | succ k =>
          simp only [VExpr.inst_bvar, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte] at h
          cases h
      | app fn' arg' =>
        simp only [VExpr.inst_app] at h
        injection h with hfn harg
        cases fn' with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero] at hfn
            rcases (VEnv.isType_iff).mp (empty_lam_bvar0_inv he' (Or.inl hfn)) with ⟨_, hl⟩
            have hok := (empty_isDefEq_headOk ((VEnv.hasType_iff).mp hl)).1
            exact (hbad (headOk_mono hok (by omega))).elim
          | succ k =>
            simp only [VExpr.inst_bvar, Nat.not_lt_zero, Nat.add_one_ne_zero, ↓reduceIte] at hfn
            cases hfn
        | lam D' body' =>
          simp only [VExpr.inst_lam] at hfn
          injection hfn with hD' hbody'
          have hb0 : body' = .bvar 0 := inst_one_eq_bvar_zero hbody'
          subst hb0
          have hbad' : ¬ HeadOk (50 + (A :: Δ).length) D' := by
            intro hok
            have he'ok : HeadOk (50 + Δ.length) e' :=
              headOk_mono (empty_isDefEq_headOk he').1 (by omega)
            have hins := headOk_inst (m := 50 + Δ.length) (k := 0) hok
              (by simpa only [Nat.sub_zero] using he'ok) (Nat.zero_le _)
            rw [hD'] at hins
            exact hbad hins
          have hC : C = D' := ih₁ (Or.inl rfl) hbad'
          rw [hC, hD']
        | sort _ => simp only [VExpr.inst_sort] at hfn; cases hfn
        | const _ _ => simp only [VExpr.inst_const] at hfn; cases hfn
        | app _ _ => simp only [VExpr.inst_app] at hfn; cases hfn
        | forallE _ _ => simp only [VExpr.inst_forallE] at hfn; cases hfn
      | sort _ => simp only [VExpr.inst_sort] at h; cases h
      | const _ _ => simp only [VExpr.inst_const] at h; cases h
      | lam _ _ => simp only [VExpr.inst_lam] at h; cases h
      | forallE _ _ => simp only [VExpr.inst_forallE] at h; cases h
  | eta _ ih =>
    rcases heq with h | h
    · cases h
    · exact ih (Or.inl h) hbad
  | @proofIrrel _ p _ _ hp _ _ _ ih₂ ih₃ =>
    have hEq : p = D := by
      rcases heq with h | h
      · exact ih₂ (Or.inl h) hbad
      · exact ih₃ (Or.inl h) hbad
    subst hEq
    have hok := (empty_isDefEq_headOk hp).1
    exact (hbad (headOk_mono hok (by omega))).elim

/-- Counterexample showing that **Lemma 2.6** (`lem:instDF`, `main.tex:279-281`) fails without
context well-formedness (`E.OnCtx n Γ`), even in `VEnv.empty`. -/
theorem instDF_fails_without_ctxWF :
    ∃ (Γ : List VExpr) (α f f' β a a' : VExpr),
      VEnv.empty.IsDefEq 0 (α :: Γ) f f' β ∧
      VEnv.empty.IsDefEq 0 Γ a a' α ∧
      ¬ VEnv.empty.IsDefEq 0 Γ (f.inst a 0) (f'.inst a' 0) (β.inst a 0) := by
  let A₀ : VExpr := .forallE (.bvar 99) (.app (.bvar 99) (.bvar 0))
  let A₁ : VExpr := .bvar 98
  let Γ : List VExpr := [A₀, A₁]
  let α : VExpr := .bvar 100
  let a : VExpr := .app (.lam α (.bvar 0)) (.bvar 1)
  let a' : VExpr := .bvar 1
  let β : VExpr := .app (.bvar 100) (.bvar 0)
  let f : VExpr := .app (.bvar 1) (.bvar 0)
  let f' : VExpr := .app (.lam β (.bvar 0)) f
  refine ⟨Γ, α, f, f', β, a, a', ?_, ?_, ?_⟩
  · -- `α :: Γ ⊢ f ≡ f' : β`
    have hh : VEnv.empty.IsDefEq 0 (α :: Γ) (.bvar 1) (.bvar 1)
        (.forallE (.bvar 101) (.app (.bvar 101) (.bvar 0))) := by
      have hL : Lookup (α :: Γ) 1 A₀.lift.lift := .succ .zero
      have hty : A₀.lift.lift = .forallE (.bvar 101) (.app (.bvar 101) (.bvar 0)) := by
        have h99 : ¬ (99 < 1) := by omega
        have h100 : ¬ (100 < 1) := by omega
        simp only [A₀, VExpr.liftN_forallE, VExpr.liftN_app, VExpr.liftN_bvar,
          Nat.not_lt_zero, Nat.zero_lt_succ, Nat.zero_add, h99, h100, ↓reduceIte]
      rw [← hty]
      exact VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 0) hL
    have hx : VEnv.empty.IsDefEq 0 (α :: Γ) (.bvar 0) (.bvar 0) (.bvar 101) := by
      have hL : Lookup (α :: Γ) 0 α.lift := .zero
      simpa only [α, VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
        VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 0) hL
    have hf : VEnv.empty.IsDefEq 0 (α :: Γ) f f β := by
      have happ := VEnv.IsDefEq.appDF hh hx
      have hne : ¬ (101 = 0) := by omega
      simpa only [f, β, VExpr.inst_app, VExpr.inst_bvar, Nat.not_lt_zero, hne,
        ↓reduceIte, VExpr.liftN_zero] using happ
    have hbeta := VEnv.IsDefEq.beta (VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 0)
      (Lookup.zero (A := β) (Γ := α :: Γ))) hf
    simpa only [f', VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero,
      VExpr.inst_liftN_one] using hbeta.symm
  · -- `Γ ⊢ a ≡ a' : α`
    have hu : VEnv.empty.IsDefEq 0 Γ (.bvar 1) (.bvar 1) α := by
      have hL : Lookup Γ 1 A₁.lift.lift := .succ .zero
      simpa only [A₁, α, VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
        VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 0) hL
    have hbeta := VEnv.IsDefEq.beta (VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 0)
      (Lookup.zero (A := α) (Γ := Γ))) hu
    simpa only [a, a', VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero,
      VExpr.inst_liftN_one] using hbeta
  · -- Refute `Γ ⊢ f[a] ≡ f'[a'] : β[a]`
    intro hcontra
    have hbad : ¬ HeadOk (50 + Γ.length) (β.inst a' 0) := by
      intro hok
      have hne : ¬ (100 = 0) := by omega
      simp only [Γ, β, a', List.length_cons, List.length_nil, VExpr.inst_app, VExpr.inst_bvar,
        Nat.not_lt_zero, hne, ↓reduceIte, VExpr.liftN_zero] at hok
      have hlt : 99 < 52 := hok.1
      omega
    have hrhs : f'.inst a' 0 = .app (.lam (β.inst a' 0) (.bvar 0)) (f.inst a' 0) := by
      simp only [f', VExpr.inst_app, VExpr.inst_lam, VExpr.inst_bvar, Nat.zero_lt_succ, ↓reduceIte]
    have hty_eq := empty_app_lam_bvar0_type_of_not_headOk hcontra (Or.inr hrhs) hbad
    have hne : ¬ (100 = 0) := by omega
    simp only [β, a, a', VExpr.inst_app, VExpr.inst_bvar, Nat.not_lt_zero, hne, ↓reduceIte,
      VExpr.liftN_zero] at hty_eq
    injection hty_eq with _ ha_eq
    cases ha_eq

end Papers.arxiv_2403_14064
