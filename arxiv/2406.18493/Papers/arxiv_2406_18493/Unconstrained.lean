module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2406_18493.Syntax

/-!
# Unconstrained HORPO for Curried STRSs

Formalization of Section 2 (`sec:unconstrained`) of Cynthia Kop,
*A weakly monotonic, logically constrained, HORPO-variant* (`arXiv:2406.18493`),
covering the unconstrained equivalence `≈`, weak decrease `⊒`, strict decrease `⊐`,
and recursive path relation `⊐⊐`, together with Lemmas 1–5 and Corollary 1.

## Main definitions

* `Papers.arxiv_2406_18493.HORPOSystem`: precedence, filter, and bounded-arity
  assumptions for an unconstrained curried STRS with collapsed base sorts
  (`main.tex:136-153`).
* `Papers.arxiv_2406_18493.EqRel`: equivalence relation `≈` (`main.tex:157-167`).
* `Papers.arxiv_2406_18493.DecRel`, `Ge`, `Gt`, `Rpo`: mutually recursive decrease
  relations `⊒`, `⊐`, and `⊐⊐` (`main.tex:211-243`, with `0 ≤ i ≤ m` in `rpo_appl`).

## Main results

* `Papers.arxiv_2406_18493.EqRel.refl`, `EqRel.symm`, `EqRel.trans`, `EqRel.stable`,
  `EqRel.app_mono`, `EqRel.context_mono`: Lemma 1 (`lem:ismain`, `main.tex:171-173`).
* `Papers.arxiv_2406_18493.EqRel.comp_decRel`, `EqRel.comp_ge`, `EqRel.comp_gt`,
  `EqRel.comp_rpo`: Lemma 2 (`lem:compatibility`, `main.tex:249-251`).
* `Papers.arxiv_2406_18493.ge_gt_transGen`: Corollary 1 (`cor:compatibility`,
  `main.tex:301-303`).
* `Papers.arxiv_2406_18493.Ge.refl`: Lemma 3 (`lem:reflexive`, `main.tex:305-307`).
* `Papers.arxiv_2406_18493.Gt.leftmono`: Lemma 4 (`lem:leftmono`, `main.tex:313-316`).
* `Papers.arxiv_2406_18493.Ge.app_mono`, `Ge.context_mono`: Lemma 5 (`lem:monotonic`,
  `main.tex:334-336`).
-/

public section

namespace Papers.arxiv_2406_18493

universe u v

/-! ### Unconstrained HORPO system (Section 2 setup) -/

/-- Ingredients of an unconstrained curried STRS HORPO ordering with collapsed base sorts
(`main.tex:136-153`). -/
structure HORPOSystem (Sym : Type u) (Var : Type v) where
  /-- Type structure of each function symbol. -/
  symType : Sym → TypeStruct
  /-- Type structure of each variable. -/
  varType : Var → TypeStruct
  /-- Every type structure is inhabited by at least one variable. -/
  var_inhabited : ∀ τ : TypeStruct, ∃ x : Var, varType x = τ
  /-- Precedence quasi-ordering `⊵` on function symbols. -/
  precLe : Sym → Sym → Prop
  /-- Reflexivity of `⊵`. -/
  precLe_refl : ∀ f, precLe f f
  /-- Transitivity of `⊵`. -/
  precLe_trans : ∀ {f g h}, precLe f g → precLe g h → precLe f h
  /-- Well-foundedness of the strict precedence `⊳ := ⊵ \ ⊴`. -/
  precGt_wf : Relation.Terminating (fun f g ↦ precLe f g ∧ ¬ precLe g f)
  /-- Filter `π(f) ⊆ {0, …, arity(f) - 1}` of regarded argument indices (0-indexed). -/
  filter : Sym → Finset ℕ
  /-- Every regarded index is strictly below the maximal arity of `f`. -/
  filter_subset : ∀ f, filter f ⊆ Finset.range (arity (symType f))
  /-- Maximal arity of symbols equivalent to `f` is bounded (`main.tex:145-147`). -/
  arity_bounded : ∀ f, ∃ B, ∀ g, (precLe f g ∧ precLe g f) → arity (symType g) ≤ B

/-- Strict precedence `f ⊳ g` (`main.tex:139`). -/
@[expose] public def HORPOSystem.precGt {Sym : Type u} {Var : Type v}
    (S : HORPOSystem Sym Var) (f g : Sym) : Prop :=
  S.precLe f g ∧ ¬ S.precLe g f

/-- Precedence equivalence `f ≡ g` (`main.tex:140`). -/
@[expose] public def HORPOSystem.precEq {Sym : Type u} {Var : Type v}
    (S : HORPOSystem Sym Var) (f g : Sym) : Prop :=
  S.precLe f g ∧ S.precLe g f

/-- Reflexivity of precedence equivalence `≡`. -/
public theorem HORPOSystem.precEq_refl {Sym : Type u} {Var : Type v}
    (S : HORPOSystem Sym Var) (f : Sym) : S.precEq f f :=
  ⟨S.precLe_refl f, S.precLe_refl f⟩

/-- Symmetry of precedence equivalence `≡`. -/
public theorem HORPOSystem.precEq_symm {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {f g : Sym} (h : S.precEq f g) : S.precEq g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of precedence equivalence `≡`. -/
public theorem HORPOSystem.precEq_trans {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {f g h : Sym} (h₁ : S.precEq f g) (h₂ : S.precEq g h) :
    S.precEq f h :=
  ⟨S.precLe_trans h₁.1 h₂.1, S.precLe_trans h₂.2 h₁.2⟩

/-- Compatibility `f ≡ g ⊳ h → f ⊳ h`. -/
public theorem HORPOSystem.precEq_precGt_trans {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {f g h : Sym} (h₁ : S.precEq f g) (h₂ : S.precGt g h) :
    S.precGt f h :=
  ⟨S.precLe_trans h₁.1 h₂.1, fun hhf ↦ h₂.2 (S.precLe_trans hhf h₁.1)⟩

/-- Compatibility `f ⊳ g ≡ h → f ⊳ h`. -/
public theorem HORPOSystem.precGt_precEq_trans {Sym : Type u} {Var : Type v}
    {S : HORPOSystem Sym Var} {f g h : Sym} (h₁ : S.precGt f g) (h₂ : S.precEq g h) :
    S.precGt f h :=
  ⟨S.precLe_trans h₁.1 h₂.1, fun hhf ↦ h₁.2 (S.precLe_trans h₂.1 hhf)⟩

/-! ### Equivalence relation `≈` (Section 2.1, `main.tex:155-207`) -/

/-- The equivalence relation `s ≈ t` on curried terms (`main.tex:157-167`). -/
inductive EqRel {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    RawTerm Sym Var → RawTerm Sym Var → Prop where
  /-- `(Eq-mono)`: `x s₁ ⋯ sₙ ≈ x t₁ ⋯ tₙ` with `sᵢ ≈ tᵢ` for all `i`. -/
  | mono {x : Var} {ss ts : List (RawTerm Sym Var)} {τ : TypeStruct} :
      HasType S.symType S.varType (applyList (.var x) ss) τ →
      HasType S.symType S.varType (applyList (.var x) ts) τ →
      (hLen : ss.length = ts.length) →
      (∀ (i : ℕ) (hi : i < ss.length), EqRel S ss[i] (ts[i]'(hLen ▸ hi))) →
      EqRel S (applyList (.var x) ss) (applyList (.var x) ts)
  /-- `(Eq-args)`: `f s₁ ⋯ sₙ ≈ g t₁ ⋯ tₙ` with `f ≡ g`, `π(f) = π(g)`,
  same type structure, and `sᵢ ≈ tᵢ` for all `i ∈ π(f) ∩ {0, …, n - 1}`. -/
  | args {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τ : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τ →
      HasType S.symType S.varType (applyList (.sym g) ts) τ →
      S.symType f = S.symType g →
      S.precEq f g →
      S.filter f = S.filter g →
      (hLen : ss.length = ts.length) →
      (∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
        EqRel S ss[i] (ts[i]'(hLen ▸ hi))) →
      EqRel S (applyList (.sym f) ss) (applyList (.sym g) ts)

/-- Equivalent terms have the same type structure. -/
public theorem EqRel.same_type {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (h : EqRel S s t) :
    ∃ τ, HasType S.symType S.varType s τ ∧ HasType S.symType S.varType t τ := by
  cases h with
  | mono hs ht _ _ => exact ⟨_, hs, ht⟩
  | args hs ht _ _ _ _ _ => exact ⟨_, hs, ht⟩

/-- Equivalent terms preserve any given type judgment from left to right. -/
public theorem EqRel.hasType_right {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {τ : TypeStruct}
    (h : EqRel S s t) (hs : HasType S.symType S.varType s τ) :
    HasType S.symType S.varType t τ := by
  obtain ⟨τ', hs', ht'⟩ := h.same_type
  exact (hs.unique hs') ▸ ht'

/-- Equivalent terms preserve any given type judgment from right to left. -/
public theorem EqRel.hasType_left {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {τ : TypeStruct}
    (h : EqRel S s t) (ht : HasType S.symType S.varType t τ) :
    HasType S.symType S.varType s τ := by
  obtain ⟨τ', hs', ht'⟩ := h.same_type
  exact (ht.unique ht') ▸ hs'

/-- Inversion of `EqRel` when the left term is variable-headed. -/
private theorem eqRel_var_left {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {x : Var} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
    (h : EqRel S (applyList (.var x) ss) t) :
    ∃ ts, t = applyList (.var x) ts ∧
      ∃ (hLen : ss.length = ts.length),
        ∀ (i : ℕ) (hi : i < ss.length), EqRel S ss[i] (ts[i]'(hLen ▸ hi)) := by
  generalize hs : applyList (.var x) ss = s at h
  cases h with
  | @mono y ss' ts' τ _ _ hLen hargs =>
    obtain ⟨rfl, rfl⟩ := applyList_var_inj hs.symm
    exact ⟨ts', rfl, hLen, hargs⟩
  | @args f g ss' ts' τ _ _ _ _ _ _ _ =>
    exact absurd hs (applyList_var_ne_sym x f ss ss')

/-- Inversion of `EqRel` when the right term is variable-headed. -/
private theorem eqRel_var_right {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s : RawTerm Sym Var} {x : Var} {ts : List (RawTerm Sym Var)}
    (h : EqRel S s (applyList (.var x) ts)) :
    ∃ ss, s = applyList (.var x) ss ∧
      ∃ (hLen : ss.length = ts.length),
        ∀ (i : ℕ) (hi : i < ss.length), EqRel S ss[i] (ts[i]'(hLen ▸ hi)) := by
  generalize ht : applyList (.var x) ts = t at h
  cases h with
  | @mono y ss' ts' τ _ _ hLen hargs =>
    obtain ⟨rfl, rfl⟩ := applyList_var_inj ht.symm
    exact ⟨ss', rfl, hLen, hargs⟩
  | @args f g ss' ts' τ _ _ _ _ _ _ _ =>
    exact absurd ht (applyList_var_ne_sym x g ts ts')

/-- Inversion of `EqRel` when the left term is symbol-headed. -/
private theorem eqRel_sym_left {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
    (h : EqRel S (applyList (.sym f) ss) t) :
    ∃ g ts, t = applyList (.sym g) ts ∧
      S.symType f = S.symType g ∧ S.precEq f g ∧ S.filter f = S.filter g ∧
      ∃ (hLen : ss.length = ts.length),
        ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
          EqRel S ss[i] (ts[i]'(hLen ▸ hi)) := by
  generalize hs : applyList (.sym f) ss = s at h
  cases h with
  | @mono y ss' ts' τ _ _ _ _ =>
    exact absurd hs.symm (applyList_var_ne_sym y f ss' ss)
  | @args f' g' ss' ts' τ _ _ hty hpeq hfilt hLen hargs =>
    obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs.symm
    exact ⟨g', ts', rfl, hty, hpeq, hfilt, hLen, hargs⟩

/-- Inversion of `EqRel` when the right term is symbol-headed. -/
private theorem eqRel_sym_right {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s : RawTerm Sym Var} {g : Sym} {ts : List (RawTerm Sym Var)}
    (h : EqRel S s (applyList (.sym g) ts)) :
    ∃ f ss, s = applyList (.sym f) ss ∧
      S.symType f = S.symType g ∧ S.precEq f g ∧ S.filter f = S.filter g ∧
      ∃ (hLen : ss.length = ts.length),
        ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
          EqRel S ss[i] (ts[i]'(hLen ▸ hi)) := by
  generalize ht : applyList (.sym g) ts = t at h
  cases h with
  | @mono y ss' ts' τ _ _ _ _ =>
    exact absurd ht.symm (applyList_var_ne_sym y g ts' ts)
  | @args f' g' ss' ts' τ _ _ hty hpeq hfilt hLen hargs =>
    obtain ⟨rfl, rfl⟩ := applyList_sym_inj ht.symm
    exact ⟨f', ss', rfl, hty, hpeq, hfilt, hLen, hargs⟩

/-- Lemma 1 (`lem:ismain`, reflexivity, `main.tex:171-188`): `≈` is reflexive on
well-typed terms. -/
public theorem EqRel.refl {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    {s : RawTerm Sym Var} {τ : TypeStruct}
    (hs : HasType S.symType S.varType s τ) :
    EqRel S s s := by
  induction hn : termSize s using Nat.strong_induction_on generalizing s τ with
  | ind k ih =>
    rcases eq_applyList_var_or_sym s with ⟨x, ss, rfl⟩ | ⟨f, ss, rfl⟩
    · refine .mono hs hs rfl fun i hi ↦ ?_
      have hlt : termSize ss[i] < k := hn ▸ termSize_lt_applyList (List.getElem_mem hi)
      obtain ⟨_, harg⟩ := hasType_applyList_arg hs (.var x)
      obtain ⟨_, hty⟩ := harg i hi
      exact ih _ hlt hty rfl
    · refine .args hs hs rfl (S.precEq_refl f) rfl rfl fun i hi _ ↦ ?_
      have hlt : termSize ss[i] < k := hn ▸ termSize_lt_applyList (List.getElem_mem hi)
      obtain ⟨_, harg⟩ := hasType_applyList_arg hs (.sym f)
      obtain ⟨_, hty⟩ := harg i hi
      exact ih _ hlt hty rfl

/-- Lemma 1 (`lem:ismain`, symmetry, `main.tex:171-190`): `≈` is symmetric. -/
public theorem EqRel.symm {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (h : EqRel S s t) :
    EqRel S t s := by
  induction h with
  | mono hs ht hLen _ ih =>
    refine .mono ht hs hLen.symm fun i hi ↦ ?_
    have hi' : i < _ := hLen.symm ▸ hi
    exact ih i hi'
  | args hs ht hty hpeq hfilt hLen _ ih =>
    refine .args ht hs hty.symm (S.precEq_symm hpeq) hfilt.symm hLen.symm fun i hi hmem ↦ ?_
    have hi' : i < _ := hLen.symm ▸ hi
    exact ih i hi' (hfilt ▸ hmem)

/-- Lemma 1 (`lem:ismain`, transitivity, `main.tex:171-186`): `≈` is transitive. -/
public theorem EqRel.trans {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u : RawTerm Sym Var} (h₁ : EqRel S s t) (h₂ : EqRel S t u) :
    EqRel S s u := by
  induction h₁ generalizing u with
  | mono hs ht hLen _ ih =>
    obtain ⟨us, rfl, hLen₂, hargs₂⟩ := eqRel_var_left h₂
    have hu : HasType S.symType S.varType (applyList (.var _) us) _ := h₂.hasType_right ht
    refine .mono hs hu (hLen.trans hLen₂) fun i hi ↦ ?_
    exact ih i hi (hargs₂ i (hLen ▸ hi))
  | args hs ht hty hpeq hfilt hLen _ ih =>
    obtain ⟨h, us, rfl, hty₂, hpeq₂, hfilt₂, hLen₂, hargs₂⟩ := eqRel_sym_left h₂
    have hu : HasType S.symType S.varType (applyList (.sym h) us) _ := h₂.hasType_right ht
    refine .args hs hu (hty.trans hty₂) (S.precEq_trans hpeq hpeq₂) (hfilt.trans hfilt₂)
      (hLen.trans hLen₂) fun i hi hmem ↦ ?_
    exact ih i hi hmem (hargs₂ i (hLen ▸ hi) (hfilt ▸ hmem))

/-- Lemma 1 (`lem:ismain`, stability, `main.tex:171-195`): `≈` is closed under well-typed
substitutions. -/
public theorem EqRel.stable {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {γ : Var → RawTerm Sym Var}
    (hγ : ∀ x, HasType S.symType S.varType (γ x) (S.varType x))
    (h : EqRel S s t) :
    EqRel S (subst γ s) (subst γ t) := by
  induction h with
  | @mono x ss ts τ hs ht hLen _ ih =>
    rw [subst_applyList, subst_applyList]
    simp only [subst]
    have hsγ : HasType S.symType S.varType (applyList (γ x) (ss.map (subst γ))) τ := by
      simpa [subst_applyList, subst] using hs.subst hγ
    have htγ : HasType S.symType S.varType (applyList (γ x) (ts.map (subst γ))) τ := by
      simpa [subst_applyList, subst] using ht.subst hγ
    rcases eq_applyList_var_or_sym (γ x) with ⟨y, ws, hgx⟩ | ⟨f, ws, hgx⟩
    · rw [hgx] at hsγ htγ ⊢
      rw [← applyList_append] at hsγ htγ ⊢
      rw [← applyList_append]
      have hLen' : (ws ++ ss.map (subst γ)).length = (ws ++ ts.map (subst γ)).length := by
        simp [hLen]
      refine .mono hsγ htγ hLen' fun i hi ↦ ?_
      by_cases hlt : i < ws.length
      · have h1 : (ws ++ ss.map (subst γ))[i] = ws[i] := List.getElem_append_left hlt
        have h2 : (ws ++ ts.map (subst γ))[i]'(hLen' ▸ hi) = ws[i] :=
          List.getElem_append_left hlt
        rw [h1, h2]
        have hgxTy : HasType S.symType S.varType (applyList (.var y) ws) (S.varType x) :=
          hgx ▸ hγ x
        obtain ⟨_, harg⟩ := hasType_applyList_arg hgxTy (.var y)
        obtain ⟨_, hty⟩ := harg i hlt
        exact EqRel.refl S hty
      · have hge : ws.length ≤ i := Nat.le_of_not_lt hlt
        have hsub : i - ws.length < ss.length := by
          simp only [List.length_append, List.length_map] at hi; omega
        have h1 : (ws ++ ss.map (subst γ))[i] = subst γ ss[i - ws.length] := by
          rw [List.getElem_append_right hge, List.getElem_map]
        have h2 : (ws ++ ts.map (subst γ))[i]'(hLen' ▸ hi) =
            subst γ (ts[i - ws.length]'(hLen ▸ hsub)) := by
          rw [List.getElem_append_right hge, List.getElem_map]
        rw [h1, h2]
        exact ih (i - ws.length) hsub
    · rw [hgx] at hsγ htγ ⊢
      rw [← applyList_append] at hsγ htγ ⊢
      rw [← applyList_append]
      have hLen' : (ws ++ ss.map (subst γ)).length = (ws ++ ts.map (subst γ)).length := by
        simp [hLen]
      refine .args hsγ htγ rfl (S.precEq_refl f) rfl hLen' fun i hi _ ↦ ?_
      by_cases hlt : i < ws.length
      · have h1 : (ws ++ ss.map (subst γ))[i] = ws[i] := List.getElem_append_left hlt
        have h2 : (ws ++ ts.map (subst γ))[i]'(hLen' ▸ hi) = ws[i] :=
          List.getElem_append_left hlt
        rw [h1, h2]
        have hgxTy : HasType S.symType S.varType (applyList (.sym f) ws) (S.varType x) :=
          hgx ▸ hγ x
        obtain ⟨_, harg⟩ := hasType_applyList_arg hgxTy (.sym f)
        obtain ⟨_, hty⟩ := harg i hlt
        exact EqRel.refl S hty
      · have hge : ws.length ≤ i := Nat.le_of_not_lt hlt
        have hsub : i - ws.length < ss.length := by
          simp only [List.length_append, List.length_map] at hi; omega
        have h1 : (ws ++ ss.map (subst γ))[i] = subst γ ss[i - ws.length] := by
          rw [List.getElem_append_right hge, List.getElem_map]
        have h2 : (ws ++ ts.map (subst γ))[i]'(hLen' ▸ hi) =
            subst γ (ts[i - ws.length]'(hLen ▸ hsub)) := by
          rw [List.getElem_append_right hge, List.getElem_map]
        rw [h1, h2]
        exact ih (i - ws.length) hsub
  | @args f g ss ts τ hs ht hty hpeq hfilt hLen _ ih =>
    rw [subst_applyList, subst_applyList]
    simp only [subst]
    have hsγ : HasType S.symType S.varType (applyList (.sym f) (ss.map (subst γ))) τ := by
      simpa [subst_applyList, subst] using hs.subst hγ
    have htγ : HasType S.symType S.varType (applyList (.sym g) (ts.map (subst γ))) τ := by
      simpa [subst_applyList, subst] using ht.subst hγ
    have hLen' : (ss.map (subst γ)).length = (ts.map (subst γ)).length := by simp [hLen]
    refine .args hsγ htγ hty hpeq hfilt hLen' fun i hi hmem ↦ ?_
    have hi' : i < ss.length := by simpa using hi
    simpa only [List.getElem_map] using ih i hi' hmem

/-- Lemma 1 (`lem:ismain`, monotonicity under application, `main.tex:197-206`):
if `s :: σ ⇒ τ`, `u :: σ`, `s ≈ s'`, and `u ≈ u'`, then `s u ≈ s' u'`. -/
public theorem EqRel.app_mono {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s s' u u' : RawTerm Sym Var} {σ τ : TypeStruct}
    (hs : HasType S.symType S.varType s (.arrow σ τ))
    (hu : HasType S.symType S.varType u σ)
    (hss' : EqRel S s s') (huu' : EqRel S u u') :
    EqRel S (.app s u) (.app s' u') := by
  have hs' : HasType S.symType S.varType s' (.arrow σ τ) := hss'.hasType_right hs
  have hu' : HasType S.symType S.varType u' σ := huu'.hasType_right hu
  cases hss' with
  | @mono x ss ss' _ _ _ hLen hargs =>
    rw [← applyList_concat, ← applyList_concat]
    have hLen' : (ss ++ [u]).length = (ss' ++ [u']).length := by simp [hLen]
    refine .mono (by simpa using HasType.app hs hu) (by simpa using HasType.app hs' hu')
      hLen' fun i hi ↦ ?_
    by_cases hlt : i < ss.length
    · have h1 : (ss ++ [u])[i] = ss[i] := List.getElem_append_left hlt
      have h2 : (ss' ++ [u'])[i]'(hLen' ▸ hi) = ss'[i]'(hLen ▸ hlt) :=
        List.getElem_append_left (hLen ▸ hlt)
      rw [h1, h2]
      exact hargs i hlt
    · have heq : i = ss.length := by simp at hi; omega
      subst heq
      have h1 : (ss ++ [u])[ss.length] = u := by simp
      have h2 : (ss' ++ [u'])[ss.length]'(hLen' ▸ hi) = u' := by simp [hLen]
      rw [h1, h2]
      exact huu'
  | @args f g ss ss' _ _ _ hty hpeq hfilt hLen hargs =>
    rw [← applyList_concat, ← applyList_concat]
    have hLen' : (ss ++ [u]).length = (ss' ++ [u']).length := by simp [hLen]
    refine .args (by simpa using HasType.app hs hu) (by simpa using HasType.app hs' hu')
      hty hpeq hfilt hLen' fun i hi hmem ↦ ?_
    by_cases hlt : i < ss.length
    · have h1 : (ss ++ [u])[i] = ss[i] := List.getElem_append_left hlt
      have h2 : (ss' ++ [u'])[i]'(hLen' ▸ hi) = ss'[i]'(hLen ▸ hlt) :=
        List.getElem_append_left (hLen ▸ hlt)
      rw [h1, h2]
      exact hargs i hlt hmem
    · have heq : i = ss.length := by simp at hi; omega
      subst heq
      have h1 : (ss ++ [u])[ss.length] = u := by simp
      have h2 : (ss' ++ [u'])[ss.length]'(hLen' ▸ hi) = u' := by simp [hLen]
      rw [h1, h2]
      exact huu'

/-- Lemma 1 (`lem:ismain`, context monotonicity): `≈` is monotonic in any appropriately-typed
context `C[·]`. -/
public theorem EqRel.context_mono {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {C : RawContext Sym Var} {s t : RawTerm Sym Var} {σ τ : TypeStruct}
    (hC : HasContextType S.symType S.varType C σ τ)
    (hs : HasType S.symType S.varType s σ) (hst : EqRel S s t) :
    EqRel S (C.fill s) (C.fill t) := by
  induction hC with
  | hole _ => exact hst
  | appLeft hC' hu ih =>
    exact (ih hs).app_mono (hC'.fill hs) hu (EqRel.refl S hu)
  | appRight hu hC' ih =>
    exact (EqRel.refl S hu).app_mono hu (hC'.fill hs) (ih hs)

/-! ### Mutual decrease relations `⊒`, `⊐`, and `⊐⊐` (Section 2.2, `main.tex:209-243`) -/

/-- Index tagging the three mutually recursive HORPO decrease relations (`⊒`, `⊐`, `⊐⊐`). -/
inductive DecKind : Type where
  /-- Weak decrease `⊒` (`\geqmain`). -/
  | ge : DecKind
  /-- Strict decrease `⊐` (`\grmain`). -/
  | gt : DecKind
  /-- Auxiliary recursive path relation `⊐⊐` (`\rpomain`). -/
  | rpo : DecKind

/-- Mutually recursive decrease relations `⊒`, `⊐`, and `⊐⊐` (`main.tex:211-243`,
with the repaired `0 ≤ i ≤ m` premise in `rpo_appl`). -/
inductive DecRel {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var) :
    DecKind → RawTerm Sym Var → RawTerm Sym Var → Prop where
  /-- `s ⊒ t` from `s ≈ t` (`main.tex:214`). -/
  | ge_eq {s t : RawTerm Sym Var} :
      EqRel S s t → DecRel S .ge s t
  /-- `s ⊒ t` from `s ⊐ t` (`main.tex:214`). -/
  | ge_gt {s t : RawTerm Sym Var} :
      DecRel S .gt s t → DecRel S .ge s t
  /-- `(Gr-mono)`: `x s₁ ⋯ sₙ ⊐ x t₁ ⋯ tₙ` when every `sⱼ ⊒ tⱼ` and some `sᵢ ⊐ tᵢ`. -/
  | gt_mono {x : Var} {ss ts : List (RawTerm Sym Var)} {τ : TypeStruct} :
      HasType S.symType S.varType (applyList (.var x) ss) τ →
      HasType S.symType S.varType (applyList (.var x) ts) τ →
      (hLen : ss.length = ts.length) →
      (∀ (j : ℕ) (hj : j < ss.length), DecRel S .ge ss[j] (ts[j]'(hLen ▸ hj))) →
      ∀ (i : ℕ) (hi : i < ss.length), DecRel S .gt ss[i] (ts[i]'(hLen ▸ hi)) →
      DecRel S .gt (applyList (.var x) ss) (applyList (.var x) ts)
  /-- `(Gr-args)`: `f s₁ ⋯ sₙ ⊐ g t₁ ⋯ tₙ` with `f ≡ g`, `π(f) = π(g)`,
  same type structure, `sⱼ ⊒ tⱼ` for all regarded `j`, and `sᵢ ⊐ tᵢ` for some regarded `i`. -/
  | gt_args {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τ : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τ →
      HasType S.symType S.varType (applyList (.sym g) ts) τ →
      S.symType f = S.symType g →
      S.precEq f g →
      S.filter f = S.filter g →
      (hLen : ss.length = ts.length) →
      (∀ (j : ℕ) (hj : j < ss.length), j ∈ S.filter f →
        DecRel S .ge ss[j] (ts[j]'(hLen ▸ hj))) →
      ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
        DecRel S .gt ss[i] (ts[i]'(hLen ▸ hi)) →
      DecRel S .gt (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `(Gr-rpo)`: `s ⊐ t` when `s, t` have the same type structure and `s ⊐⊐ t`. -/
  | gt_rpo {s t : RawTerm Sym Var} {τ : TypeStruct} :
      HasType S.symType S.varType s τ →
      HasType S.symType S.varType t τ →
      DecRel S .rpo s t →
      DecRel S .gt s t
  /-- `(Rpo-select)`: `f s₁ ⋯ sₙ ⊐⊐ t` if `sᵢ ⊒ t` for some regarded `i`. -/
  | rpo_select {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
      {τs τt : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType t τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
        DecRel S .ge ss[i] t →
        DecRel S .rpo (applyList (.sym f) ss) t
  /-- `(Rpo-appl)`: `f s₁ ⋯ sₙ ⊐⊐ t₀ t₁ ⋯ tₘ` if `f s₁ ⋯ sₙ ⊐⊐ tᵢ` for all `0 ≤ i ≤ m`. -/
  | rpo_appl {f : Sym} {ss : List (RawTerm Sym Var)} {t₀ : RawTerm Sym Var}
      {ts : List (RawTerm Sym Var)} {τs τt : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType (applyList t₀ ts) τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      DecRel S .rpo (applyList (.sym f) ss) t₀ →
      (∀ (i : ℕ) (hi : i < ts.length), DecRel S .rpo (applyList (.sym f) ss) ts[i]) →
      DecRel S .rpo (applyList (.sym f) ss) (applyList t₀ ts)
  /-- `(Rpo-copy)`: `f s₁ ⋯ sₙ ⊐⊐ g t₁ ⋯ tₘ` with `f ⊳ g` and `s ⊐⊐ tᵢ` for all regarded `i`. -/
  | rpo_copy {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType (applyList (.sym g) ts) τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      S.precGt f g →
      (∀ (i : ℕ) (hi : i < ts.length), i ∈ S.filter g →
        DecRel S .rpo (applyList (.sym f) ss) ts[i]) →
      DecRel S .rpo (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `(Rpo-lex)`: `f s₁ ⋯ sₙ ⊐⊐ g t₁ ⋯ tₘ` with `f ≡ g`, matching filter prefixes through `i`,
  `sⱼ ≈ tⱼ` for regarded `j < i`, `sᵢ ⊐ tᵢ`, and `s ⊐⊐ tⱼ` for regarded `j > i`. -/
  | rpo_lex {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType (applyList (.sym g) ts) τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      S.precEq f g →
      ∀ (i : ℕ) (his : i < ss.length) (hit : i < ts.length),
        i ∈ S.filter f →
        i ∈ S.filter g →
        (∀ j ≤ i, j ∈ S.filter f ↔ j ∈ S.filter g) →
        (∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
          j < i → j ∈ S.filter f → EqRel S ss[j] ts[j]) →
        DecRel S .gt ss[i] ts[i] →
        (∀ (j : ℕ) (hjt : j < ts.length),
          i < j → j ∈ S.filter g → DecRel S .rpo (applyList (.sym f) ss) ts[j]) →
        DecRel S .rpo (applyList (.sym f) ss) (applyList (.sym g) ts)

/-- Weak unconstrained HORPO relation `s ⊒ t` (`main.tex:214`). -/
public abbrev Ge {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (s t : RawTerm Sym Var) : Prop :=
  DecRel S .ge s t

/-- Strict unconstrained HORPO relation `s ⊐ t` (`main.tex:215-225`). -/
public abbrev Gt {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (s t : RawTerm Sym Var) : Prop :=
  DecRel S .gt s t

/-- Auxiliary recursive path relation `s ⊐⊐ t` (`main.tex:226-243`). -/
public abbrev Rpo {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    (s t : RawTerm Sym Var) : Prop :=
  DecRel S .rpo s t

/-- Characterization `s ⊒ t ↔ s ≈ t ∨ s ⊐ t`. -/
public theorem ge_iff {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} :
    Ge S s t ↔ EqRel S s t ∨ Gt S s t := by
  constructor
  · intro h
    cases h with
    | ge_eq heq => exact Or.inl heq
    | ge_gt hgt => exact Or.inr hgt
  · rintro (heq | hgt)
    · exact .ge_eq heq
    · exact .ge_gt hgt

/-- Strictly related terms have the same type structure. -/
public theorem Gt.same_type {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (h : Gt S s t) :
    ∃ τ, HasType S.symType S.varType s τ ∧ HasType S.symType S.varType t τ := by
  cases h with
  | gt_mono hs ht _ _ _ _ _ => exact ⟨_, hs, ht⟩
  | gt_args hs ht _ _ _ _ _ _ _ _ _ => exact ⟨_, hs, ht⟩
  | gt_rpo hs ht _ => exact ⟨_, hs, ht⟩

/-- Weakly related terms have the same type structure. -/
public theorem Ge.same_type {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (h : Ge S s t) :
    ∃ τ, HasType S.symType S.varType s τ ∧ HasType S.symType S.varType t τ := by
  cases h with
  | ge_eq heq => exact heq.same_type
  | ge_gt hgt => exact Gt.same_type hgt

/-- `Gt` preserves typing from left to right. -/
public theorem Gt.hasType_right {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {τ : TypeStruct}
    (h : Gt S s t) (hs : HasType S.symType S.varType s τ) :
    HasType S.symType S.varType t τ := by
  obtain ⟨τ', hs', ht'⟩ := Gt.same_type h
  exact (hs.unique hs') ▸ ht'

/-- `Ge` preserves typing from left to right. -/
public theorem Ge.hasType_right {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} {τ : TypeStruct}
    (h : Ge S s t) (hs : HasType S.symType S.varType s τ) :
    HasType S.symType S.varType t τ := by
  obtain ⟨τ', hs', ht'⟩ := Ge.same_type h
  exact (hs.unique hs') ▸ ht'

/-- `Rpo` implies both terms are well-typed. -/
public theorem Rpo.wellTyped {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t : RawTerm Sym Var} (h : Rpo S s t) :
    WellTyped S.symType S.varType s ∧ WellTyped S.symType S.varType t := by
  cases h with
  | rpo_select hs ht _ _ _ _ _ => exact ⟨hs.wellTyped, ht.wellTyped⟩
  | rpo_appl hs ht _ _ _ => exact ⟨hs.wellTyped, ht.wellTyped⟩
  | rpo_copy hs ht _ _ _ => exact ⟨hs.wellTyped, ht.wellTyped⟩
  | rpo_lex hs ht _ _ _ _ _ _ _ _ _ _ _ => exact ⟨hs.wellTyped, ht.wellTyped⟩

/-! ### Properties (Section 2.3, `main.tex:245-358`) -/

/-- Lemma 2 (`lem:compatibility`, unified form for `⊒`, `⊐`, `⊐⊐`, `main.tex:249-299`):
if `s ≈ t` and `t R u` for `R ∈ {⊒, ⊐, ⊐⊐}`, then `s R u`. -/
public theorem EqRel.comp_decRel {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {k : DecKind} {s t u : RawTerm Sym Var}
    (hst : EqRel S s t) (htu : DecRel S k t u) :
    DecRel S k s u := by
  induction htu generalizing s with
  | ge_eq heq => exact .ge_eq (hst.trans heq)
  | ge_gt _ ih => exact .ge_gt (ih hst)
  | @gt_mono x ts us τ ht hu hLen _ i hi _ ih_ge ih_gt =>
    obtain ⟨ss, rfl, hLen₁, hargs₁⟩ := eqRel_var_right hst
    have hs : HasType S.symType S.varType (applyList (.var x) ss) τ := hst.hasType_left ht
    refine .gt_mono hs hu (hLen₁.trans hLen)
      (fun j hj ↦ ih_ge j (hLen₁ ▸ hj) (hargs₁ j hj))
      i (hLen₁.symm ▸ hi) (ih_gt (hargs₁ i (hLen₁.symm ▸ hi)))
  | @gt_args g h ts us τ ht hu hty hpeq hfilt hLen _ i hi hmem _ ih_ge ih_gt =>
    obtain ⟨f, ss, rfl, hty₁, hpeq₁, hfilt₁, hLen₁, hargs₁⟩ := eqRel_sym_right hst
    have hs : HasType S.symType S.varType (applyList (.sym f) ss) τ := hst.hasType_left ht
    refine .gt_args hs hu (hty₁.trans hty) (S.precEq_trans hpeq₁ hpeq) (hfilt₁.trans hfilt)
      (hLen₁.trans hLen)
      (fun j hj hmemj ↦ ih_ge j (hLen₁ ▸ hj) (hfilt₁ ▸ hmemj) (hargs₁ j hj hmemj))
      i (hLen₁.symm ▸ hi) (hfilt₁.symm ▸ hmem)
      (ih_gt (hargs₁ i (hLen₁.symm ▸ hi) (hfilt₁.symm ▸ hmem)))
  | gt_rpo ht hu _ ih =>
    exact .gt_rpo (hst.hasType_left ht) hu (ih hst)
  | @rpo_select g ts u τt τu hts hu htail i hi hmem _ ih =>
    obtain ⟨f, ss, rfl, hty₁, _, hfilt₁, hLen₁, hargs₁⟩ := eqRel_sym_right hst
    have hs : HasType S.symType S.varType (applyList (.sym f) ss) τt := hst.hasType_left hts
    have htail' : ∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      rw [hfilt₁]
      exact htail j (hLen₁ ▸ hj1) (hty₁ ▸ hj2)
    have hi' : i < ss.length := hLen₁.symm ▸ hi
    have hmem' : i ∈ S.filter f := hfilt₁.symm ▸ hmem
    exact .rpo_select hs hu htail' i hi' hmem' (ih (hargs₁ i hi' hmem'))
  | @rpo_appl g ts u₀ us τt τu hts hu htail _ _ ih₀ ihs =>
    obtain ⟨f, ss, rfl, hty₁, _, hfilt₁, hLen₁, _⟩ := eqRel_sym_right hst
    have hs : HasType S.symType S.varType (applyList (.sym f) ss) τt := hst.hasType_left hts
    have htail' : ∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      rw [hfilt₁]
      exact htail j (hLen₁ ▸ hj1) (hty₁ ▸ hj2)
    exact .rpo_appl hs hu htail' (ih₀ hst) (fun i hi ↦ ihs i hi hst)
  | @rpo_copy g h ts us τt τu hts hu htail hpgt _ ih =>
    obtain ⟨f, ss, rfl, hty₁, hpeq₁, hfilt₁, hLen₁, _⟩ := eqRel_sym_right hst
    have hs : HasType S.symType S.varType (applyList (.sym f) ss) τt := hst.hasType_left hts
    have htail' : ∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      rw [hfilt₁]
      exact htail j (hLen₁ ▸ hj1) (hty₁ ▸ hj2)
    exact .rpo_copy hs hu htail' (S.precEq_precGt_trans hpeq₁ hpgt)
      (fun i hi hmem ↦ ih i hi hmem hst)
  | @rpo_lex g h ts us τt τu hts hu htail hpeq i hit hiu hmemg hmemh hpref heqs _ _ ihgt ihrpo =>
    obtain ⟨f, ss, rfl, hty₁, hpeq₁, hfilt₁, hLen₁, hargs₁⟩ := eqRel_sym_right hst
    have hs : HasType S.symType S.varType (applyList (.sym f) ss) τt := hst.hasType_left hts
    have htail' : ∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      rw [hfilt₁]
      exact htail j (hLen₁ ▸ hj1) (hty₁ ▸ hj2)
    have his : i < ss.length := hLen₁.symm ▸ hit
    have hmemf : i ∈ S.filter f := hfilt₁.symm ▸ hmemg
    refine .rpo_lex hs hu htail' (S.precEq_trans hpeq₁ hpeq) i his hiu hmemf hmemh
      (fun j hj ↦ by rw [hfilt₁]; exact hpref j hj)
      (fun j hjs hju hji hmemj ↦
        (hargs₁ j hjs hmemj).trans (heqs j (hLen₁ ▸ hjs) hju hji (hfilt₁ ▸ hmemj)))
      (ihgt (hargs₁ i his hmemf))
      (fun j hju hij hmemj ↦ ihrpo j hju hij hmemj hst)

/-- Lemma 2 (`lem:compatibility` for `⊒`, `main.tex:249-251`): `s ≈ t ⊒ u` implies `s ⊒ u`. -/
public theorem EqRel.comp_ge {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u : RawTerm Sym Var} (h₁ : EqRel S s t) (h₂ : Ge S t u) : Ge S s u :=
  h₁.comp_decRel h₂

/-- Lemma 2 (`lem:compatibility` for `⊐`, `main.tex:249-251`): `s ≈ t ⊐ u` implies `s ⊐ u`. -/
public theorem EqRel.comp_gt {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u : RawTerm Sym Var} (h₁ : EqRel S s t) (h₂ : Gt S t u) : Gt S s u :=
  h₁.comp_decRel h₂

/-- Lemma 2 (`lem:compatibility` for `⊐⊐`, `main.tex:249-251`): `s ≈ t ⊐⊐ u` implies `s ⊐⊐ u`. -/
public theorem EqRel.comp_rpo {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u : RawTerm Sym Var} (h₁ : EqRel S s t) (h₂ : Rpo S t u) : Rpo S s u :=
  h₁.comp_decRel h₂

/-- Corollary 1 (`cor:compatibility`, `main.tex:301-303`): `s ⊒ t ⊐ u` implies `s ⊐⁺ u`. -/
public theorem ge_gt_transGen {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u : RawTerm Sym Var} (h₁ : Ge S s t) (h₂ : Gt S t u) :
    Relation.TransGen (Gt S) s u := by
  cases h₁ with
  | ge_eq heq => exact .single (heq.comp_gt h₂)
  | ge_gt hgt => exact .tail (.single hgt) h₂

/-- Lemma 3 (`lem:reflexive`, `main.tex:305-307`): `⊒` is reflexive on well-typed terms. -/
public theorem Ge.refl {Sym : Type u} {Var : Type v} (S : HORPOSystem Sym Var)
    {s : RawTerm Sym Var} {τ : TypeStruct}
    (hs : HasType S.symType S.varType s τ) :
    Ge S s s :=
  .ge_eq (EqRel.refl S hs)

/-- Auxiliary lifting lemma for Lemma 4 (`main.tex:326-331`):
if `f s₁ ⋯ sₙ ⊐⊐ t` and `f s₁ ⋯ sₙ u` is well-typed, then `f s₁ ⋯ sₙ u ⊐⊐ t`. -/
private theorem rpo_append_arg {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {f : Sym} {ss : List (RawTerm Sym Var)} {u t : RawTerm Sym Var} {τ' : TypeStruct}
    (h : Rpo S (applyList (.sym f) ss) t)
    (hsu : HasType S.symType S.varType (applyList (.sym f) (ss ++ [u])) τ') :
    Rpo S (applyList (.sym f) (ss ++ [u])) t := by
  have hgen : ∀ {k : DecKind} {s t : RawTerm Sym Var}, DecRel S k s t →
      k = .rpo →
      ∀ {f : Sym} {ss : List (RawTerm Sym Var)} {u : RawTerm Sym Var} {τ' : TypeStruct},
        s = applyList (.sym f) ss →
        HasType S.symType S.varType (applyList (.sym f) (ss ++ [u])) τ' →
        Rpo S (applyList (.sym f) (ss ++ [u])) t := by
    intro k s t hrel
    induction hrel with
    | ge_eq _ => intro hk; cases hk
    | ge_gt _ _ => intro hk; cases hk
    | gt_mono _ _ _ _ _ _ _ _ _ => intro hk; cases hk
    | gt_args _ _ _ _ _ _ _ _ _ _ _ _ _ => intro hk; cases hk
    | gt_rpo _ _ _ _ => intro hk; cases hk
    | @rpo_select f' ss' t' τs τt _ ht htail i hi hmem hge _ =>
      intro _ f₀ ss₀ u₀ τ₀ hs hsu₀
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      have htail' : ∀ j, (ss' ++ [u₀]).length ≤ j → j < arity (S.symType f') →
          j ∈ S.filter f' := by
        intro j hj1 hj2
        exact htail j (by simp at hj1; omega) hj2
      have hi' : i < (ss' ++ [u₀]).length := by simp; omega
      refine .rpo_select hsu₀ ht htail' i hi' hmem ?_
      simpa [List.getElem_append_left hi] using hge
    | @rpo_appl f' ss' t₀ ts τs τt _ ht htail _ _ ih₀ ihs =>
      intro _ f₀ ss₀ u₀ τ₀ hs hsu₀
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      have htail' : ∀ j, (ss' ++ [u₀]).length ≤ j → j < arity (S.symType f') →
          j ∈ S.filter f' := by
        intro j hj1 hj2
        exact htail j (by simp at hj1; omega) hj2
      exact .rpo_appl hsu₀ ht htail' (ih₀ rfl rfl hsu₀) (fun i hi ↦ ihs i hi rfl rfl hsu₀)
    | @rpo_copy f' g' ss' ts τs τt _ ht htail hpgt _ ih =>
      intro _ f₀ ss₀ u₀ τ₀ hs hsu₀
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      have htail' : ∀ j, (ss' ++ [u₀]).length ≤ j → j < arity (S.symType f') →
          j ∈ S.filter f' := by
        intro j hj1 hj2
        exact htail j (by simp at hj1; omega) hj2
      exact .rpo_copy hsu₀ ht htail' hpgt (fun i hi hmem ↦ ih i hi hmem rfl rfl hsu₀)
    | @rpo_lex f' g' ss' ts τs τt _ ht htail hpeq i his hit hmemf hmemg hpref heqs hgt _ _
        ihrpo =>
      intro _ f₀ ss₀ u₀ τ₀ hs hsu₀
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj hs
      have htail' : ∀ j, (ss' ++ [u₀]).length ≤ j → j < arity (S.symType f') →
          j ∈ S.filter f' := by
        intro j hj1 hj2
        exact htail j (by simp at hj1; omega) hj2
      have his' : i < (ss' ++ [u₀]).length := by simp; omega
      refine .rpo_lex hsu₀ ht htail' hpeq i his' hit hmemf hmemg hpref
        (fun j hjs hjt hji hmemj ↦ ?_)
        (by simpa [List.getElem_append_left his] using hgt)
        (fun j hjt hij hmemj ↦ ihrpo j hjt hij hmemj rfl rfl hsu₀)
      have hjs' : j < ss'.length := by omega
      simpa [List.getElem_append_left hjs'] using heqs j hjs' hjt hji hmemj
  exact hgen h rfl rfl hsu

/-- Lemma 4 (`lem:leftmono`, `main.tex:313-316`):
if `s ⊐ t` with `s :: σ ⇒ τ` and `u ⊒ v` with `u :: σ`, then `s u ⊐ t v`. -/
public theorem Gt.leftmono {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s t u v : RawTerm Sym Var} {σ τ : TypeStruct}
    (hst : Gt S s t) (hs : HasType S.symType S.varType s (.arrow σ τ))
    (huv : Ge S u v) (hu : HasType S.symType S.varType u σ) :
    Gt S (.app s u) (.app t v) := by
  have ht : HasType S.symType S.varType t (.arrow σ τ) := Gt.hasType_right hst hs
  have hv : HasType S.symType S.varType v σ := Ge.hasType_right huv hu
  cases hst with
  | @gt_mono x ss ts _ _ _ hLen hge i hi hgti =>
    rw [← applyList_concat, ← applyList_concat]
    have hLen' : (ss ++ [u]).length = (ts ++ [v]).length := by simp [hLen]
    refine .gt_mono (by simpa using HasType.app hs hu) (by simpa using HasType.app ht hv)
      hLen' (fun j hj ↦ ?_) i (by simp; omega) ?_
    · by_cases hlt : j < ss.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (hLen ▸ hlt)]
        exact hge j hlt
      · have heq : j = ss.length := by simp at hj; omega
        subst heq
        have h1 : (ss ++ [u])[ss.length] = u := by simp
        have h2 : (ts ++ [v])[ss.length]'(hLen' ▸ hj) = v := by simp [hLen]
        rw [h1, h2]
        exact huv
    · rw [List.getElem_append_left hi, List.getElem_append_left (hLen ▸ hi)]
      exact hgti
  | @gt_args f g ss ts _ _ _ hty hpeq hfilt hLen hge i hi hmem hgti =>
    rw [← applyList_concat, ← applyList_concat]
    have hLen' : (ss ++ [u]).length = (ts ++ [v]).length := by simp [hLen]
    refine .gt_args (by simpa using HasType.app hs hu) (by simpa using HasType.app ht hv)
      hty hpeq hfilt hLen' (fun j hj hmemj ↦ ?_) i (by simp; omega) hmem ?_
    · by_cases hlt : j < ss.length
      · rw [List.getElem_append_left hlt, List.getElem_append_left (hLen ▸ hlt)]
        exact hge j hlt hmemj
      · have heq : j = ss.length := by simp at hj; omega
        subst heq
        have h1 : (ss ++ [u])[ss.length] = u := by simp
        have h2 : (ts ++ [v])[ss.length]'(hLen' ▸ hj) = v := by simp [hLen]
        rw [h1, h2]
        exact huv
    · rw [List.getElem_append_left hi, List.getElem_append_left (hLen ▸ hi)]
      exact hgti
  | gt_rpo _ _ hrpo =>
    have hhead : ∃ f ss, s = applyList (.sym f) ss ∧
        ∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      cases hrpo with
      | rpo_select _ _ htail _ _ _ _ => exact ⟨_, _, rfl, htail⟩
      | rpo_appl _ _ htail _ _ => exact ⟨_, _, rfl, htail⟩
      | rpo_copy _ _ htail _ _ => exact ⟨_, _, rfl, htail⟩
      | rpo_lex _ _ htail _ _ _ _ _ _ _ _ _ _ => exact ⟨_, _, rfl, htail⟩
    obtain ⟨f, ss, rfl, htail⟩ := hhead
    have hsu : HasType S.symType S.varType (applyList (.sym f) (ss ++ [u])) τ := by
      simpa using HasType.app hs hu
    have htv : HasType S.symType S.varType (applyList t [v]) τ := by
      simpa using HasType.app ht hv
    have hsu_rpo_t : Rpo S (applyList (.sym f) (ss ++ [u])) t := rpo_append_arg hrpo hsu
    have hlen_lt : ss.length < arity (S.symType f) := by
      obtain ⟨har, _⟩ := hasType_applyList_arg hs (.sym f)
      simp only [arity_arrow] at har
      omega
    have hmem_last : ss.length ∈ S.filter f := htail ss.length (le_refl _) hlen_lt
    have htail' : ∀ j, (ss ++ [u]).length ≤ j → j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simp at hj1; omega) hj2
    have hsu_rpo_v : Rpo S (applyList (.sym f) (ss ++ [u])) v := by
      refine .rpo_select hsu hv htail' ss.length (by simp) hmem_last ?_
      simpa using huv
    have hsu_rpo_tv : Rpo S (applyList (.sym f) (ss ++ [u])) (applyList t [v]) := by
      refine .rpo_appl hsu htv htail' hsu_rpo_t fun i hi ↦ ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using hsu_rpo_v
    exact .gt_rpo (HasType.app hs hu) (HasType.app ht hv) (by simpa using hsu_rpo_tv)

/-- Lemma 5 (`lem:monotonic`, binary application form, `main.tex:334-358`):
if `s :: σ ⇒ τ`, `u :: σ`, `s ⊒ s'`, and `u ⊒ u'`, then `s u ⊒ s' u'`. -/
public theorem Ge.app_mono {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {s s' u u' : RawTerm Sym Var} {σ τ : TypeStruct}
    (hs : HasType S.symType S.varType s (.arrow σ τ))
    (hu : HasType S.symType S.varType u σ)
    (hss' : Ge S s s') (huu' : Ge S u u') :
    Ge S (.app s u) (.app s' u') := by
  cases hss' with
  | ge_eq heqs =>
    cases huu' with
    | ge_eq hequ => exact .ge_eq (heqs.app_mono hs hu hequ)
    | ge_gt hgtu =>
      have hs' : HasType S.symType S.varType s' (.arrow σ τ) := heqs.hasType_right hs
      have hu' : HasType S.symType S.varType u' σ := Gt.hasType_right hgtu hu
      cases heqs with
      | @mono x ss ss' _ _ _ hLen hargs =>
        rw [← applyList_concat, ← applyList_concat]
        have hLen' : (ss ++ [u]).length = (ss' ++ [u']).length := by simp [hLen]
        refine .ge_gt (.gt_mono (by simpa using HasType.app hs hu)
          (by simpa using HasType.app hs' hu') hLen' (fun i hi ↦ ?_) ss.length (by simp) ?_)
        · by_cases hlt : i < ss.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left (hLen ▸ hlt)]
            exact .ge_eq (hargs i hlt)
          · have heq : i = ss.length := by simp at hi; omega
            subst heq
            have h1 : (ss ++ [u])[ss.length] = u := by simp
            have h2 : (ss' ++ [u'])[ss.length]'(hLen' ▸ hi) = u' := by simp [hLen]
            rw [h1, h2]
            exact .ge_gt hgtu
        · have h1 : (ss ++ [u])[ss.length] = u := by simp
          have h2 : (ss' ++ [u'])[ss.length]'(by simp [hLen]) = u' := by simp [hLen]
          rw [h1, h2]
          exact hgtu
      | @args f g ss ss' _ _ _ hty hpeq hfilt hLen hargs =>
        rw [← applyList_concat, ← applyList_concat]
        have hLen' : (ss ++ [u]).length = (ss' ++ [u']).length := by simp [hLen]
        by_cases hmem_last : ss.length ∈ S.filter f
        · refine .ge_gt (.gt_args (by simpa using HasType.app hs hu)
            (by simpa using HasType.app hs' hu') hty hpeq hfilt hLen' (fun i hi hmem ↦ ?_)
            ss.length (by simp) hmem_last ?_)
          · by_cases hlt : i < ss.length
            · rw [List.getElem_append_left hlt, List.getElem_append_left (hLen ▸ hlt)]
              exact .ge_eq (hargs i hlt hmem)
            · have heq : i = ss.length := by simp at hi; omega
              subst heq
              have h1 : (ss ++ [u])[ss.length] = u := by simp
              have h2 : (ss' ++ [u'])[ss.length]'(hLen' ▸ hi) = u' := by simp [hLen]
              rw [h1, h2]
              exact .ge_gt hgtu
          · have h1 : (ss ++ [u])[ss.length] = u := by simp
            have h2 : (ss' ++ [u'])[ss.length]'(by simp [hLen]) = u' := by simp [hLen]
            rw [h1, h2]
            exact hgtu
        · refine .ge_eq (.args (by simpa using HasType.app hs hu)
            (by simpa using HasType.app hs' hu') hty hpeq hfilt hLen' fun i hi hmem ↦ ?_)
          have hlt : i < ss.length := by
            simp only [List.length_append, List.length_singleton] at hi
            by_contra hge
            have heq : i = ss.length := by omega
            exact hmem_last (heq ▸ hmem)
          rw [List.getElem_append_left hlt, List.getElem_append_left (hLen ▸ hlt)]
          exact hargs i hlt hmem
  | ge_gt hgts => exact .ge_gt (Gt.leftmono hgts hs huu' hu)

/-- Lemma 5 (`lem:monotonic`, full context form, `main.tex:334-358`):
`⊒` is monotonic in every appropriately-typed context `C[·]`. -/
public theorem Ge.context_mono {Sym : Type u} {Var : Type v} {S : HORPOSystem Sym Var}
    {C : RawContext Sym Var} {s t : RawTerm Sym Var} {σ τ : TypeStruct}
    (hC : HasContextType S.symType S.varType C σ τ)
    (hs : HasType S.symType S.varType s σ) (hst : Ge S s t) :
    Ge S (C.fill s) (C.fill t) := by
  induction hC with
  | hole _ => exact hst
  | appLeft hC' hu ih =>
    exact Ge.app_mono (hC'.fill hs) hu (ih hs) (Ge.refl S hu)
  | appRight hu hC' ih =>
    exact Ge.app_mono hu (hC'.fill hs) (Ge.refl S hu) (ih hs)

end Papers.arxiv_2406_18493
