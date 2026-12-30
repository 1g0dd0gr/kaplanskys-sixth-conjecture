/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.BarComplex.Bar
public import LeanK6.ColoredSpheres.BarComplex.Sep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.4: from the separability section to localized homology

The degree-zero data use the enveloping ring B ⊗ₖ Bᵐᵒᵖ. The augmented modules are
identified additively with B ⊗ᵣ B and B, and the compatibility of their actions is
tested on pure tensors. The hypotheses specify exactness, projectivity, and the
comparison of cycle classes with the localization of the original complexes.
-/
noncomputable section
open TensorProduct LinearMap Module
namespace LeanK6.ColoredSpheres.Bar

variable {k R B : Type*} [Field k] [CommRing R] [Ring B] [Algebra k B] [Algebra R B]


/-- From a splitting with the two outside linearity laws to a
linear section over the enveloping algebra. -/
theorem sectionOfSplit (s : SplitMul R B)
    {P Q : Type*} [AddCommGroup P] [Module (B ⊗[k] Bᵐᵒᵖ) P] [AddCommGroup Q] [Module (B ⊗[k] Bᵐᵒᵖ) Q]
    (p : P ≃+ (B ⊗[R] B)) (q : Q ≃+ B) (f : P →ₗ[(B ⊗[k] Bᵐᵒᵖ)] Q)
    (hp : ∀ (a b : B) (z : P), p ((a ⊗ₜ[k] MulOpposite.op b) • z) =
      TensorProduct.map (mulLeft R a) LinearMap.id
        (TensorProduct.map LinearMap.id (mulRight R b) (p z)))
    (hq : ∀ (a b : B) (z : Q), q ((a ⊗ₜ[k] MulOpposite.op b) • z) = a * (q z * b))
    (hf : ∀ z, q (f z) = LinearMap.mul' R B (p z)) :
    ∃ g : Q →ₗ[(B ⊗[k] Bᵐᵒᵖ)] P, f.comp g = LinearMap.id := by
  let g : Q →+ P := p.symm.toAddMonoidHom.comp (s.sec.toAddMonoidHom.comp q.toAddMonoidHom)
  have he (z : Q) : p (g z) = s.sec (q z) := p.apply_symm_apply _
  have hl (t : (B ⊗[k] Bᵐᵒᵖ)) (z : Q) : g (t • z) = t • g z := by
    induction t using TensorProduct.induction_on with
    | zero =>
      exact (congrArg g (zero_smul (B ⊗[k] Bᵐᵒᵖ) z)).trans
        ((map_zero g).trans (zero_smul (B ⊗[k] Bᵐᵒᵖ) (g z)).symm)
    | tmul a b =>
      apply p.injective
      change p (g ((a ⊗ₜ[k] MulOpposite.op b.unop) • z)) =
        p ((a ⊗ₜ[k] MulOpposite.op b.unop) • g z)
      rw [he,hq,s.left,s.right,hp,he]
    | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
  let u : Q →ₗ[(B ⊗[k] Bᵐᵒᵖ)] P := {g with map_smul' := hl}
  refine ⟨u,?_⟩
  apply LinearMap.ext
  intro z
  apply q.injective
  change q (f (g z)) = q z
  rw [hf,he,s.splits]

section Local
variable (U : Type*) [AddCommGroup U] [Module k U] [Module (B ⊗[k] Bᵐᵒᵖ)ᵐᵒᵖ U]
  {P Q : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module (B ⊗[k] Bᵐᵒᵖ) (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module (B ⊗[k] Bᵐᵒᵖ) (Q n)]
  [∀ n, Module k (P n)] [∀ n, Module k (Q n)]
  [∀ n, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (P n)] [∀ n, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (Q n)]
  [∀ n : ℕ, Projective (B ⊗[k] Bᵐᵒᵖ) (Q (n+1))]

/-- Local resolution criterion for the surjectivity in §3.4. -/
theorem thirdOfSplit (s : SplitMul R B)
    (d : ∀ n, P (n+1) →ₗ[(B ⊗[k] Bᵐᵒᵖ)] P n) (b : ∀ n, Q (n+1) →ₗ[(B ⊗[k] Bᵐᵒᵖ)] Q n)
    (f : ∀ n, P n →ₗ[(B ⊗[k] Bᵐᵒᵖ)] Q n)
    (d₀ : Function.Surjective (d 0))
    (dp : ∀ n, range (d (n+1)) = ker (d n))
    (bq : ∀ n, range (b (n+1)) = ker (b n))
    (comm : ∀ n, (b n).comp (f (n+1)) = (f n).comp (d n))
    (p : P 0 ≃+ (B ⊗[R] B)) (q : Q 0 ≃+ B)
    (hp : ∀ (a c : B) (z : P 0), p ((a ⊗ₜ[k] MulOpposite.op c) • z) =
      TensorProduct.map (mulLeft R a) LinearMap.id
        (TensorProduct.map LinearMap.id (mulRight R c) (p z)))
    (hq : ∀ (a c : B) (z : Q 0), q ((a ⊗ₜ[k] MulOpposite.op c) • z) = a * (q z * c))
    (hf : ∀ z, q (f 0 z) = LinearMap.mul' R B (p z))
    {M N : Type*} (L : M → N)
    (src : ker (tens k U (d 3)) → M)
    (tgt : ker (tens k U (b 3)) → N)
    (onto : Function.Surjective tgt)
    (boundary : ∀ x y : ker (tens k U (b 3)),
      (x.val - y.val) ∈ range (tens k U (b 4)) → tgt x = tgt y)
    (compare : ∀ y : ker (tens k U (d 3)), ∀ hy : tens k U (f 4) y.val ∈ ker (tens k U (b 3)),
      L (src y) = tgt ⟨tens k U (f 4) y.val,hy⟩) :
    Function.Surjective L :=
  thirdSurjective k U d b f d₀ dp bq comm (sectionOfSplit s p q (f 0) hp hq hf)
    L src tgt onto boundary compare

end Local
end LeanK6.ColoredSpheres.Bar

