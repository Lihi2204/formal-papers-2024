module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew L. Daggitt, Wen Kokke, Robert
   Atkey, "Compiling High-Level Neural Network Specifications into VNN-LIB Queries",
   arXiv:2402.01353, https://arxiv.org/abs/2402.01353. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01353.Syntax

/-!
# Blocking Theory for WHNF Vehicle Values (Section 3.3)

This module formalizes Section 3.3 (`sec:blocking`, `main.tex:826-882`) of `arXiv:2402.01353`,
establishing the exact definitions of compilable boolean values and blocked expressions,
proving both formal lemmas of the paper (`lem:blocked-vectors-indices` and `lem:blocked-bool`),
their finite-variable-free corollary, and verifying the paper's blocking examples.

## Main definitions

* `IsCompilable`: Definition (Compilable), `main.tex:830-832`.
* `StepDir`, `ValuePath`, `subtermAt`, `replaceAt`, `replaceAll`: subexpression positions and
  simultaneous literal substitution.
* `IsBlockedBy`, `IsBlocked`: Definition (Blocked), `main.tex:835-837`.
* `IsVecOrIndexBlocker`, `IsBoolBlocker`, `IsNoFiniteVarsBlocker`: blocker classifications.

## Main results

* `blocked_vectors_and_indices`: Lemma 1 (`lem:blocked-vectors-indices`, `main.tex:839-861`).
* `non_compilable_booleans`: Lemma 2 (`lem:blocked-bool`, `main.tex:863-874`).
* `non_compilable_booleans_no_finite_vars`: finite-variable-free corollary (`main.tex:876-881`).
* `example_add_blocked`, `example_add_not_blocked_left_only`, `example_fold_map_blocked_by_xs`,
  `example_fold_map_blocked_by_map`: formal verification of the blocking examples (`main.tex:838`).
-/

public section

namespace Papers.arxiv_2402_01353

/-- Definition (Compilable), `main.tex:830-832`:
a `Value` of type `Bool` is *compilable* iff its outermost constructor is one of the 12 boolean
or relational constructors `BoolLiteral`, `Not`, `And`, `Or`, `If`, `Equal`, `NotEqual`,
`VectorEqual`, `VectorNotEqual`, `Order`, `Exists`, `Forall`. -/
def IsCompilable : Value → Prop
  | .boolLit _ => True
  | .not _ => True
  | .and _ _ => True
  | .or _ _ => True
  | .ite _ _ _ => True
  | .eq _ _ => True
  | .neq _ _ => True
  | .vecEq _ _ => True
  | .vecNeq _ _ => True
  | .order _ _ _ => True
  | .existsV _ _ _ => True
  | .forallV _ _ _ => True
  | _ => False

@[simp] theorem isCompilable_boolLit (b : Bool) : IsCompilable (.boolLit b) := by trivial
@[simp] theorem isCompilable_not (e : Value) : IsCompilable (.not e) := by trivial
@[simp] theorem isCompilable_and (e₁ e₂ : Value) : IsCompilable (.and e₁ e₂) := by trivial
@[simp] theorem isCompilable_or (e₁ e₂ : Value) : IsCompilable (.or e₁ e₂) := by trivial
@[simp] theorem isCompilable_ite (c t f : Value) : IsCompilable (.ite c t f) := by trivial
@[simp] theorem isCompilable_eq (e₁ e₂ : Value) : IsCompilable (.eq e₁ e₂) := by trivial
@[simp] theorem isCompilable_neq (e₁ e₂ : Value) : IsCompilable (.neq e₁ e₂) := by trivial
@[simp] theorem isCompilable_vecEq (xs ys : Value) : IsCompilable (.vecEq xs ys) := by trivial
@[simp] theorem isCompilable_vecNeq (xs ys : Value) : IsCompilable (.vecNeq xs ys) := by trivial
@[simp] theorem isCompilable_order (op : OrderOp) (e₁ e₂ : Value) :
    IsCompilable (.order op e₁ e₂) := by trivial
@[simp] theorem isCompilable_existsV (b : Binder) (env : Env) (body : Expr) :
    IsCompilable (.existsV b env body) := by trivial
@[simp] theorem isCompilable_forallV (b : Binder) (env : Env) (body : Expr) :
    IsCompilable (.forallV b env body) := by trivial
@[simp] theorem not_isCompilable_var (l : Level) (sp : List Value) :
    ¬ IsCompilable (.var l sp) := by exact id
@[simp] theorem not_isCompilable_at (xs i : Value) : ¬ IsCompilable (.at xs i) := by exact id
@[simp] theorem not_isCompilable_fold (f init xs : Value) :
    ¬ IsCompilable (.fold f init xs) := by exact id

/-- Direction stepping into an immediate subexpression of a `Value`. -/
inductive StepDir where
  /-- Left child of `Value.add`. -/
  | addL : StepDir
  /-- Right child of `Value.add`. -/
  | addR : StepDir
  /-- Left child of `Value.mul`. -/
  | mulL : StepDir
  /-- Right child of `Value.mul`. -/
  | mulR : StepDir
  /-- Vector child of `Value.at`. -/
  | atVec : StepDir
  /-- Index child of `Value.at`. -/
  | atIdx : StepDir
  /-- Left child of `Value.vecAdd`. -/
  | vecAddL : StepDir
  /-- Right child of `Value.vecAdd`. -/
  | vecAddR : StepDir
  /-- Vector child of `Value.map`. -/
  | mapVec : StepDir
  /-- Vector child of `Value.fold`. -/
  | foldVec : StepDir
  /-- Argument child of `Value.netApp`. -/
  | netAppArg : StepDir
  deriving DecidableEq, Repr

/-- Path addressing a subexpression position inside a `Value`. -/
abbrev ValuePath := List StepDir

/-- Extract the subexpression at path `p` inside `v`, if valid. -/
def subtermAt (v : Value) : ValuePath → Option Value
  | [] => some v
  | d :: p =>
    match v, d with
    | .add e₁ _, .addL => subtermAt e₁ p
    | .add _ e₂, .addR => subtermAt e₂ p
    | .mul e₁ _, .mulL => subtermAt e₁ p
    | .mul _ e₂, .mulR => subtermAt e₂ p
    | .at xs _, .atVec => subtermAt xs p
    | .at _ i, .atIdx => subtermAt i p
    | .vecAdd xs _, .vecAddL => subtermAt xs p
    | .vecAdd _ ys, .vecAddR => subtermAt ys p
    | .map _ xs, .mapVec => subtermAt xs p
    | .fold _ _ xs, .foldVec => subtermAt xs p
    | .netApp _ arg, .netAppArg => subtermAt arg p
    | _, _ => none

/-- Replace the subexpression at path `p` inside `v` with `r`. -/
def replaceAt (v : Value) (p : ValuePath) (r : Value) : Value :=
  match p with
  | [] => r
  | d :: p =>
    match v, d with
    | .add e₁ e₂, .addL => .add (replaceAt e₁ p r) e₂
    | .add e₁ e₂, .addR => .add e₁ (replaceAt e₂ p r)
    | .mul e₁ e₂, .mulL => .mul (replaceAt e₁ p r) e₂
    | .mul e₁ e₂, .mulR => .mul e₁ (replaceAt e₂ p r)
    | .at xs i, .atVec => .at (replaceAt xs p r) i
    | .at xs i, .atIdx => .at xs (replaceAt i p r)
    | .vecAdd xs ys, .vecAddL => .vecAdd (replaceAt xs p r) ys
    | .vecAdd xs ys, .vecAddR => .vecAdd xs (replaceAt ys p r)
    | .map f xs, .mapVec => .map f (replaceAt xs p r)
    | .fold f init xs, .foldVec => .fold f init (replaceAt xs p r)
    | .netApp name arg, .netAppArg => .netApp name (replaceAt arg p r)
    | v, _ => v

/-- Simultaneously apply a list of `(path, replacement)` updates to `v`. -/
def replaceAll (v : Value) (updates : List (ValuePath × Value)) : Value :=
  updates.foldl (fun acc u => replaceAt acc u.1 u.2) v

/-- Prefix-disjointness of subexpression paths: no selected subexpression sits inside another. -/
def DisjointPaths (ps : List ValuePath) : Prop :=
  ps.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p)

/-- Lift a list of typed subexpression positions under a single child direction `d`. -/
def liftPaths (d : StepDir) (S : List (ValuePath × Ty)) : List (ValuePath × Ty) :=
  S.map (fun p => (d :: p.1, p.2))

@[simp] theorem subtermAt_nil (v : Value) : subtermAt v [] = some v := by simp [subtermAt]
@[simp] theorem subtermAt_add_left (e₁ e₂ : Value) (p : ValuePath) :
    subtermAt (.add e₁ e₂) (.addL :: p) = subtermAt e₁ p := by simp [subtermAt]
@[simp] theorem subtermAt_add_right (e₁ e₂ : Value) (p : ValuePath) :
    subtermAt (.add e₁ e₂) (.addR :: p) = subtermAt e₂ p := by simp [subtermAt]
@[simp] theorem subtermAt_at_vec (xs i : Value) (p : ValuePath) :
    subtermAt (.at xs i) (.atVec :: p) = subtermAt xs p := by simp [subtermAt]
@[simp] theorem subtermAt_at_idx (xs i : Value) (p : ValuePath) :
    subtermAt (.at xs i) (.atIdx :: p) = subtermAt i p := by simp [subtermAt]
@[simp] theorem subtermAt_vecAdd_left (xs ys : Value) (p : ValuePath) :
    subtermAt (.vecAdd xs ys) (.vecAddL :: p) = subtermAt xs p := by simp [subtermAt]
@[simp] theorem subtermAt_vecAdd_right (xs ys : Value) (p : ValuePath) :
    subtermAt (.vecAdd xs ys) (.vecAddR :: p) = subtermAt ys p := by simp [subtermAt]
@[simp] theorem subtermAt_map_vec (f xs : Value) (p : ValuePath) :
    subtermAt (.map f xs) (.mapVec :: p) = subtermAt xs p := by simp [subtermAt]
@[simp] theorem subtermAt_fold_vec (f init xs : Value) (p : ValuePath) :
    subtermAt (.fold f init xs) (.foldVec :: p) = subtermAt xs p := by simp [subtermAt]

@[simp] theorem replaceAt_nil (v r : Value) : replaceAt v [] r = r := by simp [replaceAt]
@[simp] theorem replaceAll_nil (v : Value) : replaceAll v [] = v := by rfl
@[simp] theorem replaceAll_cons (v : Value) (u : ValuePath × Value)
    (us : List (ValuePath × Value)) :
    replaceAll v (u :: us) = replaceAll (replaceAt v u.1 u.2) us := by rfl

/-- Applying concatenated replacement lists applies them sequentially. -/
theorem replaceAll_append (v : Value) (us₁ us₂ : List (ValuePath × Value)) :
    replaceAll v (us₁ ++ us₂) = replaceAll (replaceAll v us₁) us₂ := by
  simp [replaceAll, List.foldl_append]

private theorem replaceAll_map_atVec (xs i : Value) (us : List (ValuePath × Value)) :
    replaceAll (.at xs i) (us.map fun u => (.atVec :: u.1, u.2)) =
      .at (replaceAll xs us) i := by
  induction us generalizing xs with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt xs u.1 u.2)

private theorem replaceAll_map_atIdx (xs i : Value) (us : List (ValuePath × Value)) :
    replaceAll (.at xs i) (us.map fun u => (.atIdx :: u.1, u.2)) =
      .at xs (replaceAll i us) := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt i u.1 u.2)

private theorem replaceAll_map_vecAddL (xs ys : Value) (us : List (ValuePath × Value)) :
    replaceAll (.vecAdd xs ys) (us.map fun u => (.vecAddL :: u.1, u.2)) =
      .vecAdd (replaceAll xs us) ys := by
  induction us generalizing xs with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt xs u.1 u.2)

private theorem replaceAll_map_vecAddR (xs ys : Value) (us : List (ValuePath × Value)) :
    replaceAll (.vecAdd xs ys) (us.map fun u => (.vecAddR :: u.1, u.2)) =
      .vecAdd xs (replaceAll ys us) := by
  induction us generalizing ys with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt ys u.1 u.2)

private theorem replaceAll_map_mapVec (f xs : Value) (us : List (ValuePath × Value)) :
    replaceAll (.map f xs) (us.map fun u => (.mapVec :: u.1, u.2)) =
      .map f (replaceAll xs us) := by
  induction us generalizing xs with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt xs u.1 u.2)

private theorem replaceAll_map_foldVec (f init xs : Value) (us : List (ValuePath × Value)) :
    replaceAll (.fold f init xs) (us.map fun u => (.foldVec :: u.1, u.2)) =
      .fold f init (replaceAll xs us) := by
  induction us generalizing xs with
  | nil => rfl
  | cons u us ih => simpa [replaceAll, replaceAt] using ih (replaceAt xs u.1 u.2)

private theorem zip_liftPaths (d : StepDir) (S : List (ValuePath × Ty)) (lits : List Value) :
    ((liftPaths d S).map Prod.fst).zip lits =
      ((S.map Prod.fst).zip lits).map (fun u => (d :: u.1, u.2)) := by
  induction S generalizing lits with
  | nil => simp [liftPaths]
  | cons p ps ih =>
    cases lits with
    | nil => simp [liftPaths]
    | cons lit lits =>
      simp only [liftPaths, List.map_cons, List.zip_cons_cons]
      exact congrArg ((d :: p.1, lit) :: ·) (ih lits)

private theorem list_forall₂_length_eq {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem list_forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private theorem list_forall₂_split_left {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys : List β}
    (h : List.Forall₂ R (xs₁ ++ xs₂) ys) :
    ∃ ys₁ ys₂, List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ ∧ ys = ys₁ ++ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => exact ⟨[], ys, .nil, h, rfl⟩
  | cons x xs ih =>
    cases h with
    | cons hr hrest =>
      obtain ⟨ys₁, ys₂, h₁, h₂, rfl⟩ := ih hrest
      exact ⟨_ :: ys₁, ys₂, .cons hr h₁, h₂, rfl⟩

private theorem disjointPaths_lift (d : StepDir) {ps : List ValuePath}
    (h : DisjointPaths ps) : DisjointPaths (ps.map (d :: ·)) := by
  unfold DisjointPaths at h ⊢
  rw [List.pairwise_map]
  refine h.imp ?_
  intro p q ⟨hpq, hqp⟩
  refine ⟨fun hpre => hpq ?_, fun hpre => hqp ?_⟩
  · rcases hpre with ⟨t, ht⟩
    exact ⟨t, (List.cons.inj ht).2⟩
  · rcases hpre with ⟨t, ht⟩
    exact ⟨t, (List.cons.inj ht).2⟩

private theorem disjointPaths_liftPaths (d : StepDir) (S : List (ValuePath × Ty))
    (h : DisjointPaths (S.map Prod.fst)) : DisjointPaths ((liftPaths d S).map Prod.fst) := by
  have hEq : (liftPaths d S).map Prod.fst = (S.map Prod.fst).map (d :: ·) := by
    simp [liftPaths, List.map_map, Function.comp_def]
  rw [hEq]
  exact disjointPaths_lift d h

private theorem disjointPaths_append_distinct {d₁ d₂ : StepDir} (hne : d₁ ≠ d₂)
    {ps qs : List ValuePath} (hp : DisjointPaths ps) (hq : DisjointPaths qs) :
    DisjointPaths (ps.map (d₁ :: ·) ++ qs.map (d₂ :: ·)) := by
  unfold DisjointPaths
  rw [List.pairwise_append]
  refine ⟨disjointPaths_lift d₁ hp, disjointPaths_lift d₂ hq, ?_⟩
  intro p hp' q hq'
  simp only [List.mem_map] at hp' hq'
  rcases hp' with ⟨p₀, _, rfl⟩
  rcases hq' with ⟨q₀, _, rfl⟩
  constructor
  · rintro ⟨t, ht⟩
    exact hne (List.cons.inj ht).1
  · rintro ⟨t, ht⟩
    exact hne (List.cons.inj ht).1.symm

private theorem disjointPaths_liftPaths_append {d₁ d₂ : StepDir} (hne : d₁ ≠ d₂)
    (S₁ S₂ : List (ValuePath × Ty))
    (h₁ : DisjointPaths (S₁.map Prod.fst)) (h₂ : DisjointPaths (S₂.map Prod.fst)) :
    DisjointPaths ((liftPaths d₁ S₁ ++ liftPaths d₂ S₂).map Prod.fst) := by
  have hEq : (liftPaths d₁ S₁ ++ liftPaths d₂ S₂).map Prod.fst =
      (S₁.map Prod.fst).map (d₁ :: ·) ++ (S₂.map Prod.fst).map (d₂ :: ·) := by
    simp [liftPaths, List.map_append, List.map_map, Function.comp_def]
  rw [hEq]
  exact disjointPaths_append_distinct hne h₁ h₂

/-- A `Value` `v` is a literal of type `τ` if it is a head literal well-typed at `τ`. -/
def IsLiteralOfTy (nsig : NetworkSig) (Δ : TyCtx) (v : Value) (τ : Ty) : Prop :=
  v.IsHeadLiteral ∧ HasTypeValue nsig Δ v τ

private theorem forall₂_liftPaths_iff (nsig : NetworkSig) (Δ : TyCtx) (d : StepDir)
    (S : List (ValuePath × Ty)) (lits : List Value) :
    List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) (liftPaths d S) lits ↔
      List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) S lits := by
  induction S generalizing lits with
  | nil => simp [liftPaths]
  | cons p ps ih =>
    cases lits with
    | nil => exact iff_of_false (fun h => by cases h) (fun h => by cases h)
    | cons lit lits =>
      simp only [liftPaths, List.map_cons, List.forall₂_cons]
      exact and_congr_right fun _ => ih lits

/-- From an `Index 0` variable in scope, every type `τ` is syntactically constructible. -/
private theorem exists_expr_from_index0 (nsig : NetworkSig) (τ : Ty) :
    ∀ (Γ : TyCtx) (k : Level), Γ[k]? = some (.index 0) →
      ∃ e, Nonempty (TypingExpr nsig Γ e τ) := by
  induction τ with
  | bool => intro Γ _ _; exact ⟨.boolLit true, ⟨.boolLit true⟩⟩
  | real => intro Γ _ _; exact ⟨.realLit 0, ⟨.realLit 0⟩⟩
  | index n =>
    intro Γ k hk
    cases n with
    | zero => exact ⟨.var k, ⟨.var hk⟩⟩
    | succ n => exact ⟨.indexLit 0, ⟨.indexLit (Nat.zero_lt_succ n)⟩⟩
  | vec τ n ih =>
    intro Γ k hk
    obtain ⟨e₀, ⟨he₀⟩⟩ := ih Γ k hk
    have hvec : ∀ m, ∃ es, Nonempty (ExprVecTyping nsig Γ τ m es) := by
      intro m
      induction m with
      | zero => exact ⟨[], ⟨.nil⟩⟩
      | succ m ihm =>
        obtain ⟨es, ⟨hes⟩⟩ := ihm
        exact ⟨e₀ :: es, ⟨.cons he₀ hes⟩⟩
    obtain ⟨es, ⟨hes⟩⟩ := hvec n
    exact ⟨.vecLit es, ⟨.vecLit hes⟩⟩
  | fn τ₁ τ₂ _ ih₂ =>
    intro Γ k hk
    obtain ⟨e₂, ⟨he₂⟩⟩ := ih₂ (Γ ++ [τ₁]) k (list_getElem?_append_of_some hk)
    exact ⟨.lam ⟨"_", τ₁⟩ e₂, ⟨.lam he₂⟩⟩

/-- Simultaneously: every inhabited type has a well-typed `Expr` in every context, and every
uninhabited type eliminates to `Index 0`. -/
private theorem inhabited_expr_or_elim_index0 (nsig : NetworkSig) (τ : Ty) :
    (τ.IsInhabited → ∀ Γ, ∃ e, Nonempty (TypingExpr nsig Γ e τ)) ∧
    (¬ τ.IsInhabited → ∀ Γ e, TypingExpr nsig Γ e τ →
      ∃ e₀, Nonempty (TypingExpr nsig Γ e₀ (.index 0))) := by
  induction τ with
  | bool =>
    exact ⟨fun _ _ => ⟨.boolLit true, ⟨.boolLit true⟩⟩, fun h => False.elim (h Ty.isInhabited_bool)⟩
  | real =>
    exact ⟨fun _ _ => ⟨.realLit 0, ⟨.realLit 0⟩⟩, fun h => False.elim (h Ty.isInhabited_real)⟩
  | index n =>
    constructor
    · intro hn _
      exact ⟨.indexLit 0, ⟨.indexLit ((Ty.isInhabited_index n).1 hn)⟩⟩
    · intro hneg Γ e he
      have hn0 : n = 0 := by
        simp only [Ty.isInhabited_index, not_lt, Nat.le_zero] at hneg
        exact hneg
      subst hn0
      exact ⟨e, ⟨he⟩⟩
  | vec τ n ih =>
    constructor
    · intro hinh Γ
      rcases (Ty.isInhabited_vec_iff τ n).1 hinh with rfl | hτ
      · exact ⟨.vecLit [], ⟨.vecLit .nil⟩⟩
      · obtain ⟨e₀, ⟨he₀⟩⟩ := ih.1 hτ Γ
        have hvec : ∀ m, ∃ es, Nonempty (ExprVecTyping nsig Γ τ m es) := by
          intro m
          induction m with
          | zero => exact ⟨[], ⟨.nil⟩⟩
          | succ m ihm =>
            obtain ⟨es, ⟨hes⟩⟩ := ihm
            exact ⟨e₀ :: es, ⟨.cons he₀ hes⟩⟩
        obtain ⟨es, ⟨hes⟩⟩ := hvec n
        exact ⟨.vecLit es, ⟨.vecLit hes⟩⟩
    · intro hneg Γ e he
      have hpos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hneg (Ty.isInhabited_vec_zero τ)
      have hτneg : ¬ τ.IsInhabited :=
        fun hτ => hneg ((Ty.isInhabited_vec_iff τ n).2 (Or.inr hτ))
      exact ih.2 hτneg Γ (.at e (.indexLit 0)) (.at he (.indexLit hpos))
  | fn τ₁ τ₂ ih₁ ih₂ =>
    constructor
    · intro hinh Γ
      by_cases h₂ : τ₂.IsInhabited
      · obtain ⟨e₂, ⟨he₂⟩⟩ := ih₂.1 h₂ (Γ ++ [τ₁])
        exact ⟨.lam ⟨"_", τ₁⟩ e₂, ⟨.lam he₂⟩⟩
      · have h₁neg : ¬ τ₁.IsInhabited := by
          rcases (Ty.isInhabited_fn_iff τ₁ τ₂).1 hinh with h₁ | h₂'
          · exact h₁
          · exact False.elim (h₂ h₂')
        have hself : (Γ ++ [τ₁])[Γ.length]? = some τ₁ := by simp
        obtain ⟨e₀, ⟨he₀⟩⟩ := ih₁.2 h₁neg (Γ ++ [τ₁]) (.var Γ.length) (.var hself)
        have hidx : ((Γ ++ [τ₁]) ++ [.index 0])[(Γ ++ [τ₁]).length]? = some (.index 0) := by simp
        obtain ⟨e₂, ⟨he₂⟩⟩ := exists_expr_from_index0 nsig τ₂ ((Γ ++ [τ₁]) ++ [.index 0]) _ hidx
        exact ⟨.lam ⟨"_", τ₁⟩ (.app (.lam ⟨"_", .index 0⟩ e₂) e₀), ⟨.lam (.app (.lam he₂) he₀)⟩⟩
    · intro hneg Γ e he
      have h₁ : τ₁.IsInhabited := by
        by_contra h₁neg
        exact hneg ((Ty.isInhabited_fn_iff τ₁ τ₂).2 (Or.inl h₁neg))
      have h₂neg : ¬ τ₂.IsInhabited :=
        fun h₂ => hneg ((Ty.isInhabited_fn_iff τ₁ τ₂).2 (Or.inr h₂))
      obtain ⟨e₁, ⟨he₁⟩⟩ := ih₁.1 h₁ Γ
      exact ih₂.2 h₂neg Γ (.app e e₁) (.app he he₁)

/-- Every inhabited Vehicle type (including higher-order and vector-of-function types) admits
a head-literal `Value`. -/
theorem exists_literal_of_inhabited (nsig : NetworkSig) (Δ : TyCtx) {τ : Ty}
    (hinh : τ.IsInhabited) :
    ∃ v, IsLiteralOfTy nsig Δ v τ := by
  induction τ with
  | bool => exact ⟨.boolLit true, Value.isHeadLiteral_boolLit true, ⟨.boolLit true⟩⟩
  | real => exact ⟨.realLit 0, Value.isHeadLiteral_realLit 0, ⟨.realLit 0⟩⟩
  | index n =>
    exact ⟨.indexLit 0, Value.isHeadLiteral_indexLit 0,
      ⟨.indexLit ((Ty.isInhabited_index n).1 hinh)⟩⟩
  | vec τ n ih =>
    rcases (Ty.isInhabited_vec_iff τ n).1 hinh with rfl | hτ
    · exact ⟨.vecLit [], Value.isHeadLiteral_vecLit [], ⟨.vecLit .nil⟩⟩
    · obtain ⟨v₀, _, ⟨ht₀⟩⟩ := ih hτ
      have hvt : ∀ m, ∃ vs : List Value, Nonempty (VecTyping nsig Δ τ m vs) := by
        intro m
        induction m with
        | zero => exact ⟨[], ⟨.nil⟩⟩
        | succ m ihm =>
          obtain ⟨vs, ⟨hvs⟩⟩ := ihm
          exact ⟨v₀ :: vs, ⟨.cons ht₀ hvs⟩⟩
      obtain ⟨vs, ⟨hvs⟩⟩ := hvt n
      exact ⟨.vecLit vs, Value.isHeadLiteral_vecLit vs, ⟨.vecLit hvs⟩⟩
  | fn τ₁ τ₂ _ _ =>
    have hself : [τ₁][0]? = some τ₁ := rfl
    obtain ⟨e', ⟨he'⟩⟩ := (inhabited_expr_or_elim_index0 nsig (.fn τ₁ τ₂)).1 hinh [τ₁]
    exact ⟨.lam ⟨"_", τ₁⟩ [] (.app e' (.var 0)), Value.isHeadLiteral_lam _ _ _,
      ⟨.lam .nil (.app he' (.var hself))⟩⟩

/-- Any literal of type `Real` is a `RealLiteral`. -/
theorem isLiteralOfTy_real {nsig : NetworkSig} {Δ : TyCtx} {v : Value}
    (h : IsLiteralOfTy nsig Δ v .real) : ∃ r, v = .realLit r := by
  rcases h with ⟨hlit, ⟨ht⟩⟩
  cases ht with
  | realLit r => exact ⟨r, rfl⟩
  | var _ _ => exact False.elim (Value.not_isHeadLiteral_var _ _ hlit)
  | add _ _ => exact False.elim (Value.not_isHeadLiteral_add _ _ hlit)
  | mul _ _ => exact False.elim (Value.not_isHeadLiteral_mul _ _ hlit)
  | ite _ _ _ => exact False.elim (Value.not_isHeadLiteral_ite _ _ _ hlit)
  | «at» _ _ => exact False.elim (Value.not_isHeadLiteral_at _ _ hlit)
  | fold _ _ _ => exact False.elim (Value.not_isHeadLiteral_fold _ _ _ hlit)

/-- Any literal of type `Bool` is a `BoolLiteral`. -/
theorem isLiteralOfTy_bool {nsig : NetworkSig} {Δ : TyCtx} {v : Value}
    (h : IsLiteralOfTy nsig Δ v .bool) : ∃ b, v = .boolLit b := by
  rcases h with ⟨hlit, ⟨ht⟩⟩
  cases ht with
  | boolLit b => exact ⟨b, rfl⟩
  | var _ _ => exact False.elim (Value.not_isHeadLiteral_var _ _ hlit)
  | not _ => exact False.elim (Value.not_isHeadLiteral_not _ hlit)
  | and _ _ => exact False.elim (Value.not_isHeadLiteral_and _ _ hlit)
  | or _ _ => exact False.elim (Value.not_isHeadLiteral_or _ _ hlit)
  | eq _ _ => exact False.elim (Value.not_isHeadLiteral_eq _ _ hlit)
  | neq _ _ => exact False.elim (Value.not_isHeadLiteral_neq _ _ hlit)
  | order _ _ _ => exact False.elim (Value.not_isHeadLiteral_order _ _ _ hlit)
  | ite _ _ _ => exact False.elim (Value.not_isHeadLiteral_ite _ _ _ hlit)
  | forallV _ _ => exact False.elim (Value.not_isHeadLiteral_forallV _ _ _ hlit)
  | existsV _ _ => exact False.elim (Value.not_isHeadLiteral_existsV _ _ _ hlit)
  | «at» _ _ => exact False.elim (Value.not_isHeadLiteral_at _ _ hlit)
  | vecEq _ _ => exact False.elim (Value.not_isHeadLiteral_vecEq _ _ hlit)
  | vecNeq _ _ => exact False.elim (Value.not_isHeadLiteral_vecNeq _ _ hlit)
  | fold _ _ _ => exact False.elim (Value.not_isHeadLiteral_fold _ _ _ hlit)

/-- Any literal of type `Index n` is an `IndexLiteral k` with `k < n`. -/
theorem isLiteralOfTy_index {nsig : NetworkSig} {Δ : TyCtx} {v : Value} {n : ℕ}
    (h : IsLiteralOfTy nsig Δ v (.index n)) : ∃ k, k < n ∧ v = .indexLit k := by
  rcases h with ⟨hlit, ⟨ht⟩⟩
  cases ht with
  | indexLit hk => exact ⟨_, hk, rfl⟩
  | var _ _ => exact False.elim (Value.not_isHeadLiteral_var _ _ hlit)
  | ite _ _ _ => exact False.elim (Value.not_isHeadLiteral_ite _ _ _ hlit)
  | «at» _ _ => exact False.elim (Value.not_isHeadLiteral_at _ _ hlit)
  | fold _ _ _ => exact False.elim (Value.not_isHeadLiteral_fold _ _ _ hlit)

/-- Any literal of type `Vector τ n` is a `VecLiteral vs` of length `n`. -/
theorem isLiteralOfTy_vec {nsig : NetworkSig} {Δ : TyCtx} {v : Value} {τ : Ty} {n : ℕ}
    (h : IsLiteralOfTy nsig Δ v (.vec τ n)) : ∃ vs, vs.length = n ∧ v = .vecLit vs := by
  rcases h with ⟨hlit, ⟨ht⟩⟩
  cases ht with
  | vecLit hvs => exact ⟨_, hvs.length_eq, rfl⟩
  | var _ _ => exact False.elim (Value.not_isHeadLiteral_var _ _ hlit)
  | ite _ _ _ => exact False.elim (Value.not_isHeadLiteral_ite _ _ _ hlit)
  | «at» _ _ => exact False.elim (Value.not_isHeadLiteral_at _ _ hlit)
  | vecAdd _ _ => exact False.elim (Value.not_isHeadLiteral_vecAdd _ _ hlit)
  | map _ _ => exact False.elim (Value.not_isHeadLiteral_map _ _ hlit)
  | fold _ _ _ => exact False.elim (Value.not_isHeadLiteral_fold _ _ _ hlit)
  | netApp _ _ => exact False.elim (Value.not_isHeadLiteral_netApp _ _ hlit)

/-- Definition (Blocked), `main.tex:835-837`:
a `Value` `e` is blocked by a nonempty pairwise-disjoint set of typed subexpression occurrences
`S` if:
1. every `(p, σ) ∈ S` addresses a non-literal subexpression of `e` of type `σ`,
2. at least one type-preserving literal replacement exists for `S` (non-vacuity), and
3. every type-preserving literal replacement of all subexpressions in `S` makes `e` progress
   (either taking an operational step `CanStep`, or turning `e` into a head literal when the root
   position `[]` itself is in `S`). -/
structure IsBlockedBy (nsig : NetworkSig) (Δ : TyCtx) (e : Value)
    (S : List (ValuePath × Ty)) : Prop where
  /-- The blocking set is nonempty. -/
  nonempty : S ≠ []
  /-- Blocking subexpression positions are pairwise disjoint. -/
  disjoint : DisjointPaths (S.map Prod.fst)
  /-- Each position in `S` points to a well-typed non-literal subexpression of `e`. -/
  valid_subterms :
    ∀ p ∈ S, ∃ sub, subtermAt e p.1 = some sub ∧ HasTypeValue nsig Δ sub p.2 ∧ ¬ sub.IsHeadLiteral
  /-- Non-vacuity: there exists a matching literal assignment for `S`. -/
  exists_lits : ∃ lits, List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) S lits
  /-- Replacing all subexpressions in `S` with literals of the same types allows `e` to progress. -/
  progress :
    ∀ lits, List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) S lits →
      let e' := replaceAll e ((S.map Prod.fst).zip lits)
      e'.CanStep ∨ (e'.IsHeadLiteral ∧ [] ∈ S.map Prod.fst)

/-- A `Value` is blocked (in stuck WHNF) if it is neither a head literal nor immediately
capable of stepping. -/
def IsBlocked (e : Value) : Prop :=
  ¬ e.IsHeadLiteral ∧ ¬ e.CanStep

/-- Blocker predicate for Lemma 1 (`lem:blocked-vectors-indices`, `main.tex:841`):
each blocking subexpression is a `NetworkApplication`, an `If`, or a `Var` of type `Vector`
or `Index`. -/
def IsVecOrIndexBlocker (sub : Value) (σ : Ty) : Prop :=
  (∃ name arg, sub = .netApp name arg) ∨
  (∃ c t f, sub = .ite c t f) ∨
  (∃ l, sub = .var l [] ∧ ((∃ τ n, σ = .vec τ n) ∨ (∃ n, σ = .index n)))

/-- Blocker predicate for Lemma 2 (`lem:blocked-bool`, `main.tex:865`):
each blocking subexpression is a `NetworkApplication`, an `If`, or a `Var` of type `Vector`,
`Index`, or `Bool`. -/
def IsBoolBlocker (sub : Value) (σ : Ty) : Prop :=
  (∃ name arg, sub = .netApp name arg) ∨
  (∃ c t f, sub = .ite c t f) ∨
  (∃ l, sub = .var l [] ∧ ((∃ τ n, σ = .vec τ n) ∨ (∃ n, σ = .index n) ∨ σ = .bool))

/-- Blocker predicate after eliminating finite `Index`/`Bool` quantifiers (`main.tex:880`):
each blocking subexpression is an `If`, a `NetworkApplication`, or a `Var` of type `Vector`. -/
def IsNoFiniteVarsBlocker (sub : Value) (σ : Ty) : Prop :=
  (∃ name arg, sub = .netApp name arg) ∨
  (∃ c t f, sub = .ite c t f) ∨
  (∃ l τ n, sub = .var l [] ∧ σ = .vec τ n)

private theorem isBlockedBy_root {nsig : NetworkSig} {Δ : TyCtx} {e : Value} {τ : Ty}
    (ht : TypingValue nsig Δ e τ) (hinh : τ.IsInhabited) (hnlit : ¬ e.IsHeadLiteral) :
    IsBlockedBy nsig Δ e [([], τ)] where
  nonempty := List.cons_ne_nil _ _
  disjoint := List.pairwise_singleton _ _
  valid_subterms := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨e, subtermAt_nil e, ⟨ht⟩, hnlit⟩
  exists_lits := by
    obtain ⟨lit, hlit⟩ := exists_literal_of_inhabited nsig Δ hinh
    exact ⟨[lit], List.Forall₂.cons hlit .nil⟩
  progress := by
    intro lits hlits
    cases hlits with
    | cons hlit hnil =>
      cases hnil
      exact Or.inr ⟨by simpa [replaceAll, replaceAt] using hlit.1, List.mem_singleton_self []⟩

private theorem root_mem_isLiteralOfTy {nsig : NetworkSig} {Δ : TyCtx} (e : Value) {τ : Ty}
    {S : List (ValuePath × Ty)} {lits : List Value}
    (hdisj : DisjointPaths (S.map Prod.fst))
    (hroot : [] ∈ S.map Prod.fst)
    (hsub : ∀ p ∈ S, p.1 = [] → p.2 = τ)
    (hlits : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) S lits) :
    IsLiteralOfTy nsig Δ (replaceAll e ((S.map Prod.fst).zip lits)) τ := by
  cases S with
  | nil => simp at hroot
  | cons p ps =>
    cases lits with
    | nil => cases hlits
    | cons lit rest =>
      cases hlits with
      | cons hlit hrest =>
        cases ps with
        | nil =>
          cases hrest
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hroot
          have hp1 : p.1 = [] := hroot.symm
          have hty : p.2 = τ := hsub p List.mem_cons_self hp1
          simpa [hp1, ← hty, replaceAll, replaceAt] using hlit
        | cons q qs =>
          exfalso
          simp only [DisjointPaths, List.map_cons, List.pairwise_cons] at hdisj
          rcases hdisj with ⟨hp, _⟩
          simp only [List.map_cons, List.mem_cons] at hroot
          rcases hroot with hp0 | hq0 | hqs0
          · have hq := hp q.1 List.mem_cons_self
            exact hq.1 (by rw [← hp0]; exact List.nil_prefix)
          · have hq := hp q.1 List.mem_cons_self
            exact hq.2 (by rw [← hq0]; exact List.nil_prefix)
          · have hq := hp [] (List.mem_cons_of_mem _ hqs0)
            exact hq.2 List.nil_prefix

private structure BlockingResult (nsig : NetworkSig) (Δ : TyCtx) (e : Value) (τ : Ty)
    (P : Value → Ty → Prop) : Type where
  S : List (ValuePath × Ty)
  blocked : IsBlockedBy nsig Δ e S
  root_ty : ∀ p ∈ S, p.1 = [] → p.2 = τ
  all_P : ∀ p ∈ S, ∀ sub, subtermAt e p.1 = some sub → P sub p.2

private def blockingResult_mono {nsig : NetworkSig} {Δ : TyCtx} {e : Value} {τ : Ty}
    {P Q : Value → Ty → Prop} (hPQ : ∀ sub σ, P sub σ → Q sub σ)
    (h : BlockingResult nsig Δ e τ P) : BlockingResult nsig Δ e τ Q :=
  ⟨h.S, h.blocked, h.root_ty, fun p hp sub hsub => hPQ _ _ (h.all_P p hp sub hsub)⟩

private def blockingResult_map {nsig : NetworkSig} {Δ : TyCtx} {f xs : Value}
    {τ₁ τ₂ : Ty} {n : ℕ} {P : Value → Ty → Prop}
    (hxs : BlockingResult nsig Δ xs (.vec τ₁ n) P) :
    BlockingResult nsig Δ (.map f xs) (.vec τ₂ n) P := by
  refine ⟨liftPaths .mapVec hxs.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths .mapVec hxs.S hxs.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hxs.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .mapVec hxs.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits :=
        (forall₂_liftPaths_iff nsig Δ .mapVec hxs.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_mapVec]
      rcases hxs.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_map_iff f _).2 (Or.inr hstep)
      · have hlitTy := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot hxs.root_ty hlits'
        obtain ⟨vs, _, hvs⟩ := isLiteralOfTy_vec hlitTy
        rw [hvs]
        exact Value.canStep_of_headReducible (Value.headReducible_map_vecLit f vs)
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_fold {nsig : NetworkSig} {Δ : TyCtx} {f init xs : Value}
    {τ₁ τ₂ : Ty} {n : ℕ} {P : Value → Ty → Prop}
    (hxs : BlockingResult nsig Δ xs (.vec τ₁ n) P) :
    BlockingResult nsig Δ (.fold f init xs) τ₂ P := by
  refine ⟨liftPaths .foldVec hxs.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths .foldVec hxs.S hxs.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hxs.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .foldVec hxs.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits :=
        (forall₂_liftPaths_iff nsig Δ .foldVec hxs.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_foldVec]
      rcases hxs.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_fold_iff f init _).2 (Or.inr hstep)
      · have hlitTy := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot hxs.root_ty hlits'
        obtain ⟨vs, _, hvs⟩ := isLiteralOfTy_vec hlitTy
        rw [hvs]
        exact Value.canStep_of_headReducible (Value.headReducible_fold_vecLit f init vs)
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_at_left {nsig : NetworkSig} {Δ : TyCtx} {xs : Value}
    {τ : Ty} {n k : ℕ} {P : Value → Ty → Prop} (hk : k < n)
    (hxs : BlockingResult nsig Δ xs (.vec τ n) P) :
    BlockingResult nsig Δ (.at xs (.indexLit k)) τ P := by
  refine ⟨liftPaths .atVec hxs.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths .atVec hxs.S hxs.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hxs.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .atVec hxs.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits :=
        (forall₂_liftPaths_iff nsig Δ .atVec hxs.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_atVec]
      rcases hxs.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_at_iff _ _).2 (Or.inr (Or.inl hstep))
      · have hlitTy := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot hxs.root_ty hlits'
        obtain ⟨vs, hlen, hvs⟩ := isLiteralOfTy_vec hlitTy
        rw [hvs]
        exact Value.canStep_of_headReducible
          ((Value.headReducible_at_vecLit_indexLit vs k).2 (by omega))
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_at_right {nsig : NetworkSig} {Δ : TyCtx} {vs : List Value}
    {i : Value} {τ : Ty} {n : ℕ} {P : Value → Ty → Prop} (hlen : vs.length = n)
    (hi : BlockingResult nsig Δ i (.index n) P) :
    BlockingResult nsig Δ (.at (.vecLit vs) i) τ P := by
  refine ⟨liftPaths .atIdx hi.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hi.blocked.nonempty]
    · exact disjointPaths_liftPaths .atIdx hi.S hi.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hi.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hi.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .atIdx hi.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hi.S lits :=
        (forall₂_liftPaths_iff nsig Δ .atIdx hi.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_atIdx]
      rcases hi.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_at_iff _ _).2 (Or.inr (Or.inr hstep))
      · have hlitTy := root_mem_isLiteralOfTy i hi.blocked.disjoint hroot hi.root_ty hlits'
        obtain ⟨k, hk, hkeq⟩ := isLiteralOfTy_index hlitTy
        rw [hkeq]
        exact Value.canStep_of_headReducible
          ((Value.headReducible_at_vecLit_indexLit vs k).2 (by omega))
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hi.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_at_both {nsig : NetworkSig} {Δ : TyCtx} {xs i : Value}
    {τ : Ty} {n : ℕ} {P : Value → Ty → Prop}
    (hxs : BlockingResult nsig Δ xs (.vec τ n) P)
    (hi : BlockingResult nsig Δ i (.index n) P) :
    BlockingResult nsig Δ (.at xs i) τ P := by
  refine ⟨liftPaths .atVec hxs.S ++ liftPaths .atIdx hi.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths_append (by decide) hxs.S hi.S
        hxs.blocked.disjoint hi.blocked.disjoint
    · intro p hp
      simp only [List.mem_append, liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
      · obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
        exact ⟨sub, by simpa using hsub, hty, hnlit⟩
      · obtain ⟨sub, hsub, hty, hnlit⟩ := hi.blocked.valid_subterms p₀ hp₀
        exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits₁, hlits₁⟩ := hxs.blocked.exists_lits
      obtain ⟨lits₂, hlits₂⟩ := hi.blocked.exists_lits
      exact ⟨lits₁ ++ lits₂, list_forall₂_append
        ((forall₂_liftPaths_iff nsig Δ .atVec hxs.S lits₁).2 hlits₁)
        ((forall₂_liftPaths_iff nsig Δ .atIdx hi.S lits₂).2 hlits₂)⟩
    · intro lits hlits
      rcases list_forall₂_split_left hlits with ⟨lits₁, lits₂, hl₁, hl₂, rfl⟩
      have hlen₁ : ((liftPaths .atVec hxs.S).map Prod.fst).length = lits₁.length := by
        simpa [List.length_map] using list_forall₂_length_eq hl₁
      have hl₁' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits₁ :=
        (forall₂_liftPaths_iff nsig Δ .atVec hxs.S lits₁).1 hl₁
      have hl₂' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hi.S lits₂ :=
        (forall₂_liftPaths_iff nsig Δ .atIdx hi.S lits₂).1 hl₂
      left
      rw [List.map_append, List.zip_append hlen₁, replaceAll_append,
        zip_liftPaths, zip_liftPaths, replaceAll_map_atVec, replaceAll_map_atIdx]
      rcases hxs.blocked.progress lits₁ hl₁' with hstep₁ | ⟨_, hroot₁⟩
      · exact (Value.canStep_at_iff _ _).2 (Or.inr (Or.inl hstep₁))
      · rcases hi.blocked.progress lits₂ hl₂' with hstep₂ | ⟨_, hroot₂⟩
        · exact (Value.canStep_at_iff _ _).2 (Or.inr (Or.inr hstep₂))
        · have hlit₁ := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot₁ hxs.root_ty hl₁'
          have hlit₂ := root_mem_isLiteralOfTy i hi.blocked.disjoint hroot₂ hi.root_ty hl₂'
          obtain ⟨vs, hlen, hvs⟩ := isLiteralOfTy_vec hlit₁
          obtain ⟨k, hk, hkeq⟩ := isLiteralOfTy_index hlit₂
          rw [hvs, hkeq]
          exact Value.canStep_of_headReducible
            ((Value.headReducible_at_vecLit_indexLit vs k).2 (by omega))
  · intro p hp hp0
    simp only [List.mem_append, liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hp0
  · intro p hp sub hsub
    simp only [List.mem_append, liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
    · exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)
    · exact hi.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_vecAdd_left {nsig : NetworkSig} {Δ : TyCtx} {xs : Value}
    {ws : List Value} {n : ℕ} {P : Value → Ty → Prop} (hlen : ws.length = n)
    (hxs : BlockingResult nsig Δ xs (.vec .real n) P) :
    BlockingResult nsig Δ (.vecAdd xs (.vecLit ws)) (.vec .real n) P := by
  refine ⟨liftPaths .vecAddL hxs.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths .vecAddL hxs.S hxs.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hxs.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .vecAddL hxs.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits :=
        (forall₂_liftPaths_iff nsig Δ .vecAddL hxs.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_vecAddL]
      rcases hxs.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_vecAdd_iff _ _).2 (Or.inr (Or.inl hstep))
      · have hlitTy := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot hxs.root_ty hlits'
        obtain ⟨vs, hlen', hvs⟩ := isLiteralOfTy_vec hlitTy
        rw [hvs]
        exact Value.canStep_of_headReducible
          ((Value.headReducible_vecAdd_vecLit vs ws).2 (by omega))
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_vecAdd_right {nsig : NetworkSig} {Δ : TyCtx} {vs : List Value}
    {ys : Value} {n : ℕ} {P : Value → Ty → Prop} (hlen : vs.length = n)
    (hys : BlockingResult nsig Δ ys (.vec .real n) P) :
    BlockingResult nsig Δ (.vecAdd (.vecLit vs) ys) (.vec .real n) P := by
  refine ⟨liftPaths .vecAddR hys.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hys.blocked.nonempty]
    · exact disjointPaths_liftPaths .vecAddR hys.S hys.blocked.disjoint
    · intro p hp
      simp only [liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      obtain ⟨sub, hsub, hty, hnlit⟩ := hys.blocked.valid_subterms p₀ hp₀
      exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits, hlits⟩ := hys.blocked.exists_lits
      exact ⟨lits, (forall₂_liftPaths_iff nsig Δ .vecAddR hys.S lits).2 hlits⟩
    · intro lits hlits
      have hlits' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hys.S lits :=
        (forall₂_liftPaths_iff nsig Δ .vecAddR hys.S lits).1 hlits
      left
      rw [zip_liftPaths, replaceAll_map_vecAddR]
      rcases hys.blocked.progress lits hlits' with hstep | ⟨_, hroot⟩
      · exact (Value.canStep_vecAdd_iff _ _).2 (Or.inr (Or.inr hstep))
      · have hlitTy := root_mem_isLiteralOfTy ys hys.blocked.disjoint hroot hys.root_ty hlits'
        obtain ⟨ws, hlen', hws⟩ := isLiteralOfTy_vec hlitTy
        rw [hws]
        exact Value.canStep_of_headReducible
          ((Value.headReducible_vecAdd_vecLit vs ws).2 (by omega))
  · intro p hp hp0
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩
    cases hp0
  · intro p hp sub hsub
    simp only [liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hys.all_P p₀ hp₀ sub (by simpa using hsub)

private def blockingResult_vecAdd_both {nsig : NetworkSig} {Δ : TyCtx} {xs ys : Value}
    {n : ℕ} {P : Value → Ty → Prop}
    (hxs : BlockingResult nsig Δ xs (.vec .real n) P)
    (hys : BlockingResult nsig Δ ys (.vec .real n) P) :
    BlockingResult nsig Δ (.vecAdd xs ys) (.vec .real n) P := by
  refine ⟨liftPaths .vecAddL hxs.S ++ liftPaths .vecAddR hys.S, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [liftPaths, hxs.blocked.nonempty]
    · exact disjointPaths_liftPaths_append (by decide) hxs.S hys.S
        hxs.blocked.disjoint hys.blocked.disjoint
    · intro p hp
      simp only [List.mem_append, liftPaths, List.mem_map] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
      · obtain ⟨sub, hsub, hty, hnlit⟩ := hxs.blocked.valid_subterms p₀ hp₀
        exact ⟨sub, by simpa using hsub, hty, hnlit⟩
      · obtain ⟨sub, hsub, hty, hnlit⟩ := hys.blocked.valid_subterms p₀ hp₀
        exact ⟨sub, by simpa using hsub, hty, hnlit⟩
    · obtain ⟨lits₁, hlits₁⟩ := hxs.blocked.exists_lits
      obtain ⟨lits₂, hlits₂⟩ := hys.blocked.exists_lits
      exact ⟨lits₁ ++ lits₂, list_forall₂_append
        ((forall₂_liftPaths_iff nsig Δ .vecAddL hxs.S lits₁).2 hlits₁)
        ((forall₂_liftPaths_iff nsig Δ .vecAddR hys.S lits₂).2 hlits₂)⟩
    · intro lits hlits
      rcases list_forall₂_split_left hlits with ⟨lits₁, lits₂, hl₁, hl₂, rfl⟩
      have hlen₁ : ((liftPaths .vecAddL hxs.S).map Prod.fst).length = lits₁.length := by
        simpa [List.length_map] using list_forall₂_length_eq hl₁
      have hl₁' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hxs.S lits₁ :=
        (forall₂_liftPaths_iff nsig Δ .vecAddL hxs.S lits₁).1 hl₁
      have hl₂' : List.Forall₂ (fun p lit => IsLiteralOfTy nsig Δ lit p.2) hys.S lits₂ :=
        (forall₂_liftPaths_iff nsig Δ .vecAddR hys.S lits₂).1 hl₂
      left
      rw [List.map_append, List.zip_append hlen₁, replaceAll_append,
        zip_liftPaths, zip_liftPaths, replaceAll_map_vecAddL, replaceAll_map_vecAddR]
      rcases hxs.blocked.progress lits₁ hl₁' with hstep₁ | ⟨_, hroot₁⟩
      · exact (Value.canStep_vecAdd_iff _ _).2 (Or.inr (Or.inl hstep₁))
      · rcases hys.blocked.progress lits₂ hl₂' with hstep₂ | ⟨_, hroot₂⟩
        · exact (Value.canStep_vecAdd_iff _ _).2 (Or.inr (Or.inr hstep₂))
        · have hlit₁ := root_mem_isLiteralOfTy xs hxs.blocked.disjoint hroot₁ hxs.root_ty hl₁'
          have hlit₂ := root_mem_isLiteralOfTy ys hys.blocked.disjoint hroot₂ hys.root_ty hl₂'
          obtain ⟨vs, hlen₁', hvs⟩ := isLiteralOfTy_vec hlit₁
          obtain ⟨ws, hlen₂', hws⟩ := isLiteralOfTy_vec hlit₂
          rw [hvs, hws]
          exact Value.canStep_of_headReducible
            ((Value.headReducible_vecAdd_vecLit vs ws).2 (by omega))
  · intro p hp hp0
    simp only [List.mem_append, liftPaths, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hp0
  · intro p hp sub hsub
    simp only [List.mem_append, liftPaths, List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩ | ⟨p₀, hp₀, rfl⟩
    · exact hxs.all_P p₀ hp₀ sub (by simpa using hsub)
    · exact hys.all_P p₀ hp₀ sub (by simpa using hsub)

private noncomputable def blocked_vectors_and_indices_aux {nsig : NetworkSig} {Δ : TyCtx}
    (hfo : FirstOrderCtx Δ) (hinh : InhabitedCtx Δ) :
    ∀ {e : Value} {τ : Ty}, TypingValue nsig Δ e τ →
      ((∃ A n, τ = .vec A n) ∨ (∃ n, τ = .index n)) →
      IsBlocked e →
      BlockingResult nsig Δ e τ IsVecOrIndexBlocker
  | _, _, .netApp hsig harg, _, hblk => by
    refine ⟨[([], _)], isBlockedBy_root (.netApp hsig harg)
      (TypingValue.ty_inhabited hinh (.netApp hsig harg)) hblk.1, ?_, ?_⟩
    · intro p hp _
      simp only [List.mem_singleton] at hp
      subst hp
      rfl
    · intro p hp sub hsub
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      exact Or.inl ⟨_, _, rfl⟩
  | _, _, .ite hc ht hf, _, hblk => by
    refine ⟨[([], _)], isBlockedBy_root (.ite hc ht hf)
      (TypingValue.ty_inhabited hinh (.ite hc ht hf)) hblk.1, ?_, ?_⟩
    · intro p hp _
      simp only [List.mem_singleton] at hp
      subst hp
      rfl
    · intro p hp sub hsub
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  | _, _, .var hget hsp, hty, hblk => by
    have hτ₀fo : _ := hfo _ (List.mem_of_getElem? hget)
    obtain ⟨rfl, rfl⟩ := SpineTyping.eq_nil_of_firstOrder hτ₀fo hsp
    have hvar : TypingValue nsig Δ (.var _ []) _ := .var hget .nil
    refine ⟨[([], _)], isBlockedBy_root hvar (TypingValue.ty_inhabited hinh hvar) hblk.1, ?_, ?_⟩
    · intro p hp _
      simp only [List.mem_singleton] at hp
      subst hp
      rfl
    · intro p hp sub hsub
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [subtermAt_nil, Option.some.injEq] at hsub
      subst hsub
      exact Or.inr (Or.inr ⟨_, rfl, hty⟩)
  | .map f xs, _, .map hf hxs, _, hblk => by
    have hxs_nstep : ¬ xs.CanStep := fun hs => hblk.2 ((Value.canStep_map_iff f xs).2 (Or.inr hs))
    have hxs_nlit : ¬ xs.IsHeadLiteral := by
      intro hlit
      obtain ⟨vs, _, hvs⟩ := isLiteralOfTy_vec ⟨hlit, ⟨hxs⟩⟩
      rw [hvs] at hblk
      exact hblk.2 (Value.canStep_of_headReducible (Value.headReducible_map_vecLit f vs))
    exact blockingResult_map
      (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩) ⟨hxs_nlit, hxs_nstep⟩)
  | .fold f init xs, _, .fold hf hinit hxs, _, hblk => by
    have hxs_nstep : ¬ xs.CanStep :=
      fun hs => hblk.2 ((Value.canStep_fold_iff f init xs).2 (Or.inr hs))
    have hxs_nlit : ¬ xs.IsHeadLiteral := by
      intro hlit
      obtain ⟨vs, _, hvs⟩ := isLiteralOfTy_vec ⟨hlit, ⟨hxs⟩⟩
      rw [hvs] at hblk
      exact hblk.2 (Value.canStep_of_headReducible (Value.headReducible_fold_vecLit f init vs))
    exact blockingResult_fold
      (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩) ⟨hxs_nlit, hxs_nstep⟩)
  | .at xs i, _, .at hxs hi, _, hblk => by
    classical
    have hxs_nstep : ¬ xs.CanStep :=
      fun hs => hblk.2 ((Value.canStep_at_iff xs i).2 (Or.inr (Or.inl hs)))
    have hi_nstep : ¬ i.CanStep :=
      fun hs => hblk.2 ((Value.canStep_at_iff xs i).2 (Or.inr (Or.inr hs)))
    by_cases hxs_lit : xs.IsHeadLiteral
    · have hex := isLiteralOfTy_vec ⟨hxs_lit, ⟨hxs⟩⟩
      have hi_nlit : ¬ i.IsHeadLiteral := by
        intro hilit
        obtain ⟨vs, hlen, hvs⟩ := hex
        obtain ⟨k, hk, hkeq⟩ := isLiteralOfTy_index ⟨hilit, ⟨hi⟩⟩
        rw [hvs, hkeq] at hblk
        exact hblk.2 (Value.canStep_of_headReducible
          ((Value.headReducible_at_vecLit_indexLit vs k).2 (by omega)))
      have hres := blocked_vectors_and_indices_aux hfo hinh hi (Or.inr ⟨_, rfl⟩)
        ⟨hi_nlit, hi_nstep⟩
      let vs := Classical.choose hex
      have hvsSpec := Classical.choose_spec hex
      have hvsEq : xs = Value.vecLit vs := hvsSpec.2
      exact hvsEq ▸ blockingResult_at_right hvsSpec.1 hres
    · by_cases hi_lit : i.IsHeadLiteral
      · have hex := isLiteralOfTy_index ⟨hi_lit, ⟨hi⟩⟩
        have hres := blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
          ⟨hxs_lit, hxs_nstep⟩
        let k := Classical.choose hex
        have hkSpec := Classical.choose_spec hex
        have hkEq : i = Value.indexLit k := hkSpec.2
        exact hkEq ▸ blockingResult_at_left hkSpec.1 hres
      · exact blockingResult_at_both
          (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
            ⟨hxs_lit, hxs_nstep⟩)
          (blocked_vectors_and_indices_aux hfo hinh hi (Or.inr ⟨_, rfl⟩) ⟨hi_lit, hi_nstep⟩)
  | .vecAdd xs ys, _, .vecAdd hxs hys, _, hblk => by
    classical
    have hxs_nstep : ¬ xs.CanStep :=
      fun hs => hblk.2 ((Value.canStep_vecAdd_iff xs ys).2 (Or.inr (Or.inl hs)))
    have hys_nstep : ¬ ys.CanStep :=
      fun hs => hblk.2 ((Value.canStep_vecAdd_iff xs ys).2 (Or.inr (Or.inr hs)))
    by_cases hxs_lit : xs.IsHeadLiteral
    · have hex := isLiteralOfTy_vec ⟨hxs_lit, ⟨hxs⟩⟩
      have hys_nlit : ¬ ys.IsHeadLiteral := by
        intro hylit
        obtain ⟨vs, hlen, hvs⟩ := hex
        obtain ⟨ws, hlen', hws⟩ := isLiteralOfTy_vec ⟨hylit, ⟨hys⟩⟩
        rw [hvs, hws] at hblk
        exact hblk.2 (Value.canStep_of_headReducible
          ((Value.headReducible_vecAdd_vecLit vs ws).2 (by omega)))
      have hres := blocked_vectors_and_indices_aux hfo hinh hys (Or.inl ⟨_, _, rfl⟩)
        ⟨hys_nlit, hys_nstep⟩
      let vs := Classical.choose hex
      have hvsSpec := Classical.choose_spec hex
      have hvsEq : xs = Value.vecLit vs := hvsSpec.2
      exact hvsEq ▸ blockingResult_vecAdd_right hvsSpec.1 hres
    · by_cases hys_lit : ys.IsHeadLiteral
      · have hex := isLiteralOfTy_vec ⟨hys_lit, ⟨hys⟩⟩
        have hres := blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
          ⟨hxs_lit, hxs_nstep⟩
        let ws := Classical.choose hex
        have hwsSpec := Classical.choose_spec hex
        have hwsEq : ys = Value.vecLit ws := hwsSpec.2
        exact hwsEq ▸ blockingResult_vecAdd_left hwsSpec.1 hres
      · exact blockingResult_vecAdd_both
          (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
            ⟨hxs_lit, hxs_nstep⟩)
          (blocked_vectors_and_indices_aux hfo hinh hys (Or.inl ⟨_, _, rfl⟩)
            ⟨hys_lit, hys_nstep⟩)
  | _, _, .vecLit _, _, hblk => False.elim (hblk.1 (Value.isHeadLiteral_vecLit _))
  | _, _, .indexLit _, _, hblk => False.elim (hblk.1 (Value.isHeadLiteral_indexLit _))
  | _, _, .lam _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .realLit _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .add _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .mul _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .boolLit _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .not _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .and _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .or _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .eq _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .neq _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .order _ _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .forallV _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .existsV _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .vecEq _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)
  | _, _, .vecNeq _ _, hty, _ => False.elim (by rcases hty with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h)

/-- **Lemma 1 (Blocked vectors and indices)** (`lem:blocked-vectors-indices`, `main.tex:839-861`
of `arXiv:2402.01353`):
If a blocked `Value` `e` is well-typed as a `Vector` or an `Index` in an inhabited first-order
context, there exists a set `S` of blocking subexpressions of `e` such that every blocking
subexpression in `S` is either:
(i) a `NetworkApplication`,
(ii) an `If`, or
(iii) a `Var` of type `Vector` or `Index`. -/
theorem blocked_vectors_and_indices {nsig : NetworkSig} {Δ : TyCtx} {e : Value} {τ : Ty}
    (hfo : FirstOrderCtx Δ) (hinh : InhabitedCtx Δ)
    (ht : HasTypeValue nsig Δ e τ)
    (hty : (∃ A n, τ = .vec A n) ∨ (∃ n, τ = .index n))
    (hblk : IsBlocked e) :
    ∃ S, IsBlockedBy nsig Δ e S ∧
      ∀ p ∈ S, ∀ sub, subtermAt e p.1 = some sub → IsVecOrIndexBlocker sub p.2 := by
  rcases ht with ⟨ht'⟩
  have hres := blocked_vectors_and_indices_aux hfo hinh ht' hty hblk
  exact ⟨hres.S, hres.blocked, hres.all_P⟩

/-- **Lemma 2 (Non-compilable booleans)** (`lem:blocked-bool`, `main.tex:863-874`
of `arXiv:2402.01353`):
If a normalised `Value` `e` is well-typed as `Bool` in an inhabited first-order context and is
*not* compilable, there exists a set `S` of blocking subexpressions of `e` such that every
blocking subexpression in `S` is either:
(i) a `NetworkApplication`,
(ii) an `If`, or
(iii) a `Var` of type `Vector`, `Index`, or `Bool`. -/
theorem non_compilable_booleans {nsig : NetworkSig} {Δ : TyCtx} {e : Value}
    (hfo : FirstOrderCtx Δ) (hinh : InhabitedCtx Δ)
    (ht : HasTypeValue nsig Δ e .bool)
    (hnstep : ¬ e.CanStep)
    (hnc : ¬ IsCompilable e) :
    ∃ S, IsBlockedBy nsig Δ e S ∧
      ∀ p ∈ S, ∀ sub, subtermAt e p.1 = some sub → IsBoolBlocker sub p.2 := by
  have hmono : ∀ sub σ, IsVecOrIndexBlocker sub σ → IsBoolBlocker sub σ := by
    intro sub σ h
    rcases h with h1 | h2 | ⟨l, hl, hty⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hty with hv | hi
      · exact Or.inr (Or.inr ⟨l, hl, Or.inl hv⟩)
      · exact Or.inr (Or.inr ⟨l, hl, Or.inr (Or.inl hi)⟩)
  rcases ht with ⟨ht'⟩
  match e, ht' with
  | .var _ _, .var hget hsp =>
    have hτ₀fo := hfo _ (List.mem_of_getElem? hget)
    obtain ⟨rfl, rfl⟩ := SpineTyping.eq_nil_of_firstOrder hτ₀fo hsp
    have hvar : TypingValue nsig Δ (.var _ []) .bool := .var hget .nil
    refine ⟨[([], .bool)], isBlockedBy_root hvar Ty.isInhabited_bool (by simp), ?_⟩
    intro p hp sub hsub
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [subtermAt_nil, Option.some.injEq] at hsub
    subst hsub
    exact Or.inr (Or.inr ⟨_, rfl, Or.inr (Or.inr rfl)⟩)
  | .fold f init xs, .fold hf hinit hxs =>
    have hxs_nstep : ¬ xs.CanStep :=
      fun hs => hnstep ((Value.canStep_fold_iff f init xs).2 (Or.inr hs))
    have hxs_nlit : ¬ xs.IsHeadLiteral := by
      intro hlit
      obtain ⟨vs, _, hvs⟩ := isLiteralOfTy_vec ⟨hlit, ⟨hxs⟩⟩
      rw [hvs] at hnstep
      exact hnstep (Value.canStep_of_headReducible (Value.headReducible_fold_vecLit f init vs))
    have hres := blockingResult_mono hmono
      (blockingResult_fold (f := f) (init := init) (τ₂ := .bool)
        (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
          ⟨hxs_nlit, hxs_nstep⟩))
    exact ⟨hres.S, hres.blocked, hres.all_P⟩
  | .at xs i, .at hxs hi =>
    have hxs_nstep : ¬ xs.CanStep :=
      fun hs => hnstep ((Value.canStep_at_iff xs i).2 (Or.inr (Or.inl hs)))
    have hi_nstep : ¬ i.CanStep :=
      fun hs => hnstep ((Value.canStep_at_iff xs i).2 (Or.inr (Or.inr hs)))
    by_cases hxs_lit : xs.IsHeadLiteral
    · obtain ⟨vs, hlen, hvs⟩ := isLiteralOfTy_vec ⟨hxs_lit, ⟨hxs⟩⟩
      have hi_nlit : ¬ i.IsHeadLiteral := by
        intro hilit
        obtain ⟨k, hk, hkeq⟩ := isLiteralOfTy_index ⟨hilit, ⟨hi⟩⟩
        rw [hvs, hkeq] at hnstep
        exact hnstep (Value.canStep_of_headReducible
          ((Value.headReducible_at_vecLit_indexLit vs k).2 (by omega)))
      subst hvs
      have hres := blockingResult_mono hmono
        (blockingResult_at_right (τ := .bool) hlen
          (blocked_vectors_and_indices_aux hfo hinh hi (Or.inr ⟨_, rfl⟩) ⟨hi_nlit, hi_nstep⟩))
      exact ⟨hres.S, hres.blocked, hres.all_P⟩
    · by_cases hi_lit : i.IsHeadLiteral
      · obtain ⟨k, hk, hkeq⟩ := isLiteralOfTy_index ⟨hi_lit, ⟨hi⟩⟩
        subst hkeq
        have hres := blockingResult_mono hmono
          (blockingResult_at_left hk
            (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
              ⟨hxs_lit, hxs_nstep⟩))
        exact ⟨hres.S, hres.blocked, hres.all_P⟩
      · have hres := blockingResult_mono hmono
          (blockingResult_at_both
            (blocked_vectors_and_indices_aux hfo hinh hxs (Or.inl ⟨_, _, rfl⟩)
              ⟨hxs_lit, hxs_nstep⟩)
            (blocked_vectors_and_indices_aux hfo hinh hi (Or.inr ⟨_, rfl⟩)
              ⟨hi_lit, hi_nstep⟩))
        exact ⟨hres.S, hres.blocked, hres.all_P⟩
  | .boolLit _, .boolLit _ => exact False.elim (hnc (isCompilable_boolLit _))
  | .not _, .not _ => exact False.elim (hnc (isCompilable_not _))
  | .and _ _, .and _ _ => exact False.elim (hnc (isCompilable_and _ _))
  | .or _ _, .or _ _ => exact False.elim (hnc (isCompilable_or _ _))
  | .eq _ _, .eq _ _ => exact False.elim (hnc (isCompilable_eq _ _))
  | .neq _ _, .neq _ _ => exact False.elim (hnc (isCompilable_neq _ _))
  | .order _ _ _, .order _ _ _ => exact False.elim (hnc (isCompilable_order _ _ _))
  | .ite _ _ _, .ite _ _ _ => exact False.elim (hnc (isCompilable_ite _ _ _))
  | .forallV _ _ _, .forallV _ _ => exact False.elim (hnc (isCompilable_forallV _ _ _))
  | .existsV _ _ _, .existsV _ _ => exact False.elim (hnc (isCompilable_existsV _ _ _))
  | .vecEq _ _, .vecEq _ _ => exact False.elim (hnc (isCompilable_vecEq _ _))
  | .vecNeq _ _, .vecNeq _ _ => exact False.elim (hnc (isCompilable_vecNeq _ _))

/-- **Section 3.3 Corollary** (`main.tex:876-881` of `arXiv:2402.01353`):
Once quantifiers over finite types (`Index` and `Bool`) have been expanded out so that no
variables of type `Index` or `Bool` remain in scope (`NoFiniteVarsCtx Δ`), every non-compilable
normalised `Bool` value is blocked by a set of subexpressions each of which is either:
(i) a `NetworkApplication`,
(ii) an `If`, or
(iii) a `Var` of type `Vector`. -/
theorem non_compilable_booleans_no_finite_vars {nsig : NetworkSig} {Δ : TyCtx} {e : Value}
    (hfo : FirstOrderCtx Δ) (hinh : InhabitedCtx Δ) (hnf : NoFiniteVarsCtx Δ)
    (ht : HasTypeValue nsig Δ e .bool)
    (hnstep : ¬ e.CanStep)
    (hnc : ¬ IsCompilable e) :
    ∃ S, IsBlockedBy nsig Δ e S ∧
      ∀ p ∈ S, ∀ sub, subtermAt e p.1 = some sub → IsNoFiniteVarsBlocker sub p.2 := by
  obtain ⟨S, hblk, hall⟩ := non_compilable_booleans hfo hinh ht hnstep hnc
  refine ⟨S, hblk, ?_⟩
  intro p hp sub hsub
  rcases hall p hp sub hsub with hnet | hite | ⟨l, rfl, hty⟩
  · exact Or.inl hnet
  · exact Or.inr (Or.inl hite)
  · rcases hty with ⟨A, n, hvec⟩ | ⟨n, hidx⟩ | hbool
    · exact Or.inr (Or.inr ⟨l, A, n, rfl, hvec⟩)
    · exfalso
      obtain ⟨sub', hsub', ⟨htsub⟩, _⟩ := hblk.valid_subterms p hp
      rw [hsub] at hsub'
      cases Option.some.inj hsub'
      cases htsub with
      | var hget hsp =>
        have hτ₀fo := hfo _ (List.mem_of_getElem? hget)
        obtain ⟨_, rfl⟩ := SpineTyping.eq_nil_of_firstOrder hτ₀fo hsp
        exact (hnf _ (List.mem_of_getElem? hget)).2 n hidx
    · exfalso
      obtain ⟨sub', hsub', ⟨htsub⟩, _⟩ := hblk.valid_subterms p hp
      rw [hsub] at hsub'
      cases Option.some.inj hsub'
      cases htsub with
      | var hget hsp =>
        have hτ₀fo := hfo _ (List.mem_of_getElem? hget)
        obtain ⟨_, rfl⟩ := SpineTyping.eq_nil_of_firstOrder hτ₀fo hsp
        exact (hnf _ (List.mem_of_getElem? hget)).1 hbool

/-! ### Paper Examples and Non-Vacuity Witnesses (Section 3.3, `main.tex:838`) -/

/-- Paper example (`main.tex:838`): `x + y` is blocked on `{x, y}`. -/
theorem example_add_blocked (nsig : NetworkSig) :
    IsBlockedBy nsig [.real, .real] (.add (.var 0 []) (.var 1 []))
      [([.addL], .real), ([.addR], .real)] where
  nonempty := List.cons_ne_nil _ _
  disjoint := by
    unfold DisjointPaths
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.Pairwise.nil, and_true, List.not_mem_nil, false_implies, forall_const]
    constructor <;> rintro ⟨_, h⟩ <;> cases h
  valid_subterms := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨.var 0 [], by simp, ⟨.var (by rfl) .nil⟩, by simp⟩
    · exact ⟨.var 1 [], by simp, ⟨.var (by rfl) .nil⟩, by simp⟩
  exists_lits :=
    ⟨[.realLit 0, .realLit 0],
      List.Forall₂.cons ⟨Value.isHeadLiteral_realLit 0, ⟨.realLit 0⟩⟩
        (List.Forall₂.cons ⟨Value.isHeadLiteral_realLit 0, ⟨.realLit 0⟩⟩ .nil)⟩
  progress := by
    intro lits hlits
    cases hlits with
    | cons hl₁ hrest =>
      cases hrest with
      | cons hl₂ hnil =>
        cases hnil
        obtain ⟨r₁, rfl⟩ := isLiteralOfTy_real hl₁
        obtain ⟨r₂, rfl⟩ := isLiteralOfTy_real hl₂
        left
        simpa [replaceAll, replaceAt] using
          Value.canStep_of_headReducible (Value.headReducible_add_realLit r₁ r₂)

/-- Sharpness witness for `main.tex:838`: `x + y` is *not* blocked on `{x}` alone. -/
theorem example_add_not_blocked_left_only (nsig : NetworkSig) :
    ¬ IsBlockedBy nsig [.real, .real] (.add (.var 0 []) (.var 1 [])) [([.addL], .real)] := by
  intro hblk
  have hprog := hblk.progress [.realLit 0]
    (List.Forall₂.cons ⟨Value.isHeadLiteral_realLit 0, ⟨.realLit 0⟩⟩ .nil)
  rcases hprog with hstep | ⟨hlit, _⟩
  · exact Value.not_canStep_add_realLit_var 0 1 [] (by simpa [replaceAll, replaceAt] using hstep)
  · simp [replaceAll, replaceAt] at hlit

/-- Paper example (`main.tex:838`): `fold (\x y -> x + y) 0 (map f xs)` is blocked on `{xs}`
(and simultaneously on `{map f xs}`). -/
theorem example_fold_map_blocked_by_xs (nsig : NetworkSig) :
    let addFn : Value := .lam ⟨"x", .real⟩ [] (.lam ⟨"y", .real⟩ (.add (.var 0) (.var 1)))
    let idFn : Value := .lam ⟨"x", .real⟩ [] (.var 0)
    let e : Value := .fold addFn (.realLit 0) (.map idFn (.var 0 []))
    IsBlockedBy nsig [.vec .real 2] e [([.foldVec, .mapVec], .vec .real 2)] := by
  intro addFn idFn e
  have hxs : HasTypeValue nsig [.vec .real 2] (.var 0 []) (.vec .real 2) :=
    ⟨.var (by rfl) .nil⟩
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨.var 0 [], by simp [e], hxs, by simp⟩
  · obtain ⟨lit, hlit⟩ := exists_literal_of_inhabited nsig [.vec .real 2]
      (τ := .vec .real 2) ((Ty.isInhabited_vec_iff .real 2).2 (Or.inr Ty.isInhabited_real))
    exact ⟨[lit], List.Forall₂.cons hlit .nil⟩
  · intro lits hlits
    cases hlits with
    | cons hlit hnil =>
      cases hnil
      obtain ⟨vs, _, rfl⟩ := isLiteralOfTy_vec hlit
      left
      simpa [e, replaceAll, replaceAt] using (Value.canStep_fold_iff addFn (.realLit 0) _).2
        (Or.inr (Value.canStep_of_headReducible (Value.headReducible_map_vecLit idFn vs)))

/-- Paper example (`main.tex:838`): `fold (\x y -> x + y) 0 (map f xs)` is also blocked on
`{map f xs}`. -/
theorem example_fold_map_blocked_by_map (nsig : NetworkSig) :
    let addFn : Value := .lam ⟨"x", .real⟩ [] (.lam ⟨"y", .real⟩ (.add (.var 0) (.var 1)))
    let idFn : Value := .lam ⟨"x", .real⟩ [] (.var 0)
    let e : Value := .fold addFn (.realLit 0) (.map idFn (.var 0 []))
    IsBlockedBy nsig [.vec .real 2] e [([.foldVec], .vec .real 2)] := by
  intro addFn idFn e
  have hmap : HasTypeValue nsig [.vec .real 2] (.map idFn (.var 0 [])) (.vec .real 2) :=
    ⟨.map (.lam .nil (.var (by rfl))) (.var (by rfl) .nil)⟩
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨.map idFn (.var 0 []), by simp [e], hmap, by simp⟩
  · obtain ⟨lit, hlit⟩ := exists_literal_of_inhabited nsig [.vec .real 2]
      (τ := .vec .real 2) ((Ty.isInhabited_vec_iff .real 2).2 (Or.inr Ty.isInhabited_real))
    exact ⟨[lit], List.Forall₂.cons hlit .nil⟩
  · intro lits hlits
    cases hlits with
    | cons hlit hnil =>
      cases hnil
      obtain ⟨vs, _, rfl⟩ := isLiteralOfTy_vec hlit
      left
      simpa [e, replaceAll, replaceAt] using
        Value.canStep_of_headReducible (Value.headReducible_fold_vecLit addFn (.realLit 0) vs)

/-- Joint non-vacuity witness for Lemma 1 (`blocked_vectors_and_indices`), Lemma 2
(`non_compilable_booleans`), and its corollary (`non_compilable_booleans_no_finite_vars`) on
a non-degenerate `Fold` over a `NetworkApplication` (`example7` structure). -/
theorem nonvacuity_blocking_lemmas :
    let nsig : NetworkSig := fun id => if id = 0 then some (2, 2) else none
    let Δ : TyCtx := [.vec .real 2]
    let stepFn : Value := .lam ⟨"a", .real⟩ []
      (.lam ⟨"r", .bool⟩ (.and (.order .ge (.var 0) (.realLit 0)) (.var 1)))
    let e : Value := .fold stepFn (.boolLit true) (.netApp 0 (.var 0 []))
    FirstOrderCtx Δ ∧ InhabitedCtx Δ ∧ NoFiniteVarsCtx Δ ∧
    HasTypeValue nsig Δ e .bool ∧ ¬ e.CanStep ∧ ¬ IsCompilable e := by
  intro nsig Δ stepFn e
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [e]⟩
  · intro τ hτ
    simp only [Δ, List.mem_singleton] at hτ
    subst hτ
    exact (Ty.isFirstOrder_vec .real 2).2 Ty.isFirstOrder_real
  · intro τ hτ
    simp only [Δ, List.mem_singleton] at hτ
    subst hτ
    exact (Ty.isInhabited_vec_iff .real 2).2 (Or.inr Ty.isInhabited_real)
  · intro τ hτ
    simp only [Δ, List.mem_singleton] at hτ
    subst hτ
    constructor
    · intro h; cases h
    · intro _ h; cases h
  · exact ⟨.fold
      (.lam .nil (.lam (.and (.order .ge (.var (by rfl)) (.realLit 0)) (.var (by rfl)))))
      (.boolLit true)
      (.netApp (by rfl) (.var (by rfl) .nil))⟩
  · simp [e, Value.canStep_fold_iff]

end Papers.arxiv_2402_01353
