import Mathlib
namespace CDV
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
open scoped Classical

noncomputable def ball (U : Finset V) (B : V → V → ℝ) (t : ℝ) (a : V) : ℕ → Finset V
  | 0 => {a}
  | k+1 => ball U B t a k ∪ U.filter (fun y => ∃ x ∈ ball U B t a k, t ≤ B x y)

def linked (T : Finset V) (B : V → V → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, y ∈ ball T B t x T.card

noncomputable def row (B : V → V → ℝ) (i : V) := ∑ j, B i j
noncomputable def energy (B : V → V → ℝ) (x : V → ℝ) :=
  (∑ i, x i ^ 2) - ∑ i, ∑ j, B i j * x i * x j

def sign (M : Matrix V V ℝ) := M.IsSymm ∧ ∀ i j, i ≠ j → M i j ≤ 0
def index (M : Matrix V V ℝ) :=
  ∃ c : V → ℝ, ∀ x : V → ℝ, dotProduct c x = 0 → 0 ≤ dotProduct x (M.mulVec x)
def localPD {m : ℕ} (M : Matrix V V ℝ) (p : V → Fin m) (h : ℕ) :=
  ∀ S : Finset (Fin m), S.card ≤ h → ∀ x : V → ℝ, (∀ i, p i ∉ S → x i = 0) →
    x ≠ 0 → 0 < dotProduct x (M.mulVec x)

def fiber (r : V → V) (a : V) := univ.filter (fun i => r i = a)
def roots (r : V → V) := univ.image r
def block (r : V → V) (T : Finset V) := univ.filter (fun i => r i ∈ T)

noncomputable def groupB (M : Matrix V V ℝ) (r : V → V) (a b : V) : ℝ :=
  if a = b then 0 else ∑ i ∈ fiber r a, ∑ j ∈ fiber r b, -M i j

noncomputable def lap (M : Matrix V V ℝ) (S : Finset V) (x : V → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, -M i j * (x i - x j)^2

structure Normal (M : Matrix V V ℝ) (r : V → V) (b : ℕ) (ε : ℝ) : Prop where
  idemp : ∀ i, r (r i) = r i
  cap : ∀ a, (fiber r a).card ≤ b
  rows : ∀ i, (∑ j ∈ fiber r (r i), M i j) = if i = r i then 1 else 0
  osc : ∀ (x : V → ℝ) i, (x i - x (r i))^2 ≤ ε^2 * lap M (fiber r (r i)) x

structure Test (U : Finset V) (B : V → V → ℝ) (e κ δ : ℝ) (a : V) (f : V → ℝ) : Prop where
  high : δ ≤ f a
  pos : ∀ i, 0 ≤ f i
  supp : ∀ i, i ∉ U → f i = 0
  l2 : ∑ i, f i ^ 2 ≤ 1
  sub : ∀ i ∈ U, f i ≤ (∑ j, B i j * f j) + e
  prop : ∀ i ∈ U, ∀ j ∈ U, B i j * f j ≤ f i + κ

def ready (U : Finset V) (B : V → V → ℝ) (D e κ δ : ℝ) :=
  (∀ i ∈ U, row B i ≤ D) ∧
  ∀ Z : Finset V, Z ⊆ U → (Z.card : ℝ) < δ * Fintype.card V →
    ∃ a ∈ U, ∃ f, Test U B e κ δ a f ∧ ∀ i ∈ Z, f i = 0

end CDV
