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

public import LeanK6.Rigidity.PeriodCoordinates
public import LeanK6.Moduli.MapsOfSlices
public import LeanK6.Moduli.Stacks.Orbifolds.Cover
public import LeanK6.Moduli.MarkedSpheres.PartitionInclusion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

namespace LeanK6.Divisibility.BoundaryRigidity
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.TraceBounds.AntipodeTrace
open DiskBraids DiskBraids.Cable Harmonic Unpack
open LeanK6.Statements.Boundary
open scoped unitInterval TensorProduct

def flip_product {A D N : Cover} (f : Cover.Map (A.prod D) N) : Cover.Map (D.prod A) N where
  hom := f.hom.comp (MulEquiv.prodComm : D.group × A.group ≃* A.group × D.group).toMonoidHom
  map z := f.map (z.2, z.1)
  equiv g z := f.equiv (g.2, g.1) (z.2, z.1)

section Clutching

variable {k E R A B : Type*} [Field k] [CharZero k] [AddCommGroup E] [Module k E]
  [CommGroup R] [Finite R] [Group A] [Group B] (u : Node.Branches R A B)
  (ρ : u.Glued →* Module.End k E)

/-- On the antidiagonal the linear action is trivial. Its translation
part vanishes by finiteness in characteristic zero, so every cocycle
comes from a unique cocycle on the glued component. -/
def clutchCocycles : Z ρ ≃ₗ[k] Z (ρ.comp u.clutch) := by
  apply LinearEquiv.ofBijective (resZ ρ u.clutch)
  constructor
  · intro f g h
    apply Subtype.ext
    funext y
    obtain ⟨x,rfl⟩ := u.clutch_onto y
    exact congrFun (congrArg Subtype.val h) x
  · intro b
    let p := rep (ρ.comp u.clutch) b
    have bal : ∀ t, p.T (u.a t,1) = p.T (1,u.b t) :=
      fun t => congrArg ρ (u.equal_rotations t)
    obtain ⟨q,hT,hb,_⟩ := u.descend_period p bal
    have he : q.T = ρ := by
      apply MonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := u.clutch_onto y
      exact hT x
    have hq : q.b ∈ Z ρ := by
      rw [← he]
      exact q.cross
    exact ⟨⟨q.b,hq⟩,Subtype.ext (funext hb)⟩

/-- Descent takes a coboundary to the coboundary of the same vector. -/
def descendH1 : H1 (ρ.comp u.clutch) →ₗ[k] H1 ρ :=
  Submodule.mapQ _ _ (clutchCocycles u ρ).symm.toLinearMap (by
    rintro b ⟨v,rfl⟩
    refine ⟨v,?_⟩
    apply (clutchCocycles u ρ).injective
    exact ((clutchCocycles u ρ).apply_symm_apply _).symm)

/-- Inflation in degree one for the quotient by the branch rotations. -/
def clutchH1 : H1 ρ ≃ₗ[k] H1 (ρ.comp u.clutch) :=
  { restrict ρ u.clutch with
    invFun := descendH1 u ρ
    left_inv := by
      intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact congrArg Submodule.Quotient.mk ((clutchCocycles u ρ).symm_apply_apply z)
    right_inv := by
      intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact congrArg Submodule.Quotient.mk ((clutchCocycles u ρ).apply_symm_apply z) }

theorem clutch_injective_of_finite : Function.Injective (restrict ρ u.clutch) :=
  (clutchH1 u ρ).injective

end Clutching

section Normalization

open Moduli.Partitions

variable {k E : Type*} {A G : Type} [Field k] [CharZero k] [Group A] [Group G]
  [AddCommGroup E] [Module k E]
  {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (x : Sources e d r)

omit [CharZero k] in
theorem restriction_equiv (ρ : G →* Module.End k E) (u : A ≃* G) :
    Function.Injective (restrict ρ u.toMonoidHom) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let p := rep ρ z
  exact (class_zero p).mpr (p.principal_of_surjective u.toMonoidHom u.surjective
    ((restriction_zero p u.toMonoidHom).mp hc))

theorem presentation_of_kernel {A G : Type} [Group A] [Group G] (f : A →* G)
    (onto : Function.Surjective f) {R : Subgroup A} [R.Normal] (ker : f.ker = R) :
    ∃ b : A ⧸ R ≃* G, b.toMonoidHom.comp (QuotientGroup.mk' R) = f := by
  subst R
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective f onto, MonoidHom.ext fun _ => rfl⟩

theorem boundary_inflation
    (onto : Function.Surjective (clutchMap e d x))
    (ker : (clutchMap e d x).ker = (faceNode r e d).relation.range)
    (ρ : (point e d x ⟶ point e d x) →* Module.End k E) :
    Function.Injective (restrict ρ (clutchMap e d x)) := by
  obtain ⟨b,eq⟩ := presentation_of_kernel (clutchMap e d x) onto ker
  change b.toMonoidHom.comp (faceNode r e d).clutch = _ at eq
  rw [← eq]
  intro c d' h
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ d'
  apply restriction_equiv ρ b
  apply clutch_injective_of_finite (faceNode r e d) (ρ.comp b.toMonoidHom)
  exact h

end Normalization

section Vertices

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} (M : TwistedSpheres h r) (sem : Semisimple (u.T.comp D.disk))
  (hp : 5 ≤ p.length)
  (four : ∀ i : (pieces C T 3).index, ∀ (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i), Semisimple (restriction D c hi).T →
      cls (restriction D c hi).period = 0)

local notation "atV" => (fun i => u.pull (Vertex.push D i))

include M sem four in
/-- Recover a fixed point of the original period from vanishing of the
harmonic representative in the trivialization of the four input disks. -/
theorem row_principal (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i)
    (c : Arrival C T p 3 i) : (u.pull (restriction D c hi).f).Principal := by
  let a := restriction D c hi
  have ss := restriction_semisimple D M sem (by omega) c hi
  have pr : a.period.Principal := (class_zero _).mp (four i hi c ss)
  obtain ⟨z,hz⟩ := pr
  obtain ⟨w,hw⟩ := surj_fiber D c hi z
  refine ⟨w,fun g => ?_⟩
  have inj : Function.Injective a.fiber := c.fiber.dualMap.injective
  apply inj
  change a.fiber (u.b (a.f g)) = a.fiber (w - u.T (a.f g) w)
  rw [map_sub,a.flat,show a.fiber w = z from hw]
  exact hz g

include hp M sem four in
/-- Removing a four-valent vertex gives four nonempty ordered lists. -/
theorem quad_principal (i : Vertex D) (hi : Vertex.arity D i = 4) :
    (atV i).Principal := by
  cases i with
  | none =>
    change p.length = 4 at hi
    omega
  | some v =>
    obtain ⟨m,_,φ,hφ⟩ := v
    change m+1 = 4 at hi
    obtain rfl : m = 3 := by omega
    change (u.pull φ).Principal
    obtain ⟨c,β,hβ,last,rfl⟩ := hφ
    obtain ⟨e₁,e₂,e₃,e₄,hrow,P,path⟩ := exists_row D c hβ last
    let a := anchorOf (C := C) (T := T) (p := p) 3 hrow
    obtain ⟨z,hz⟩ := (Period.principal_iff _).mp (row_principal D M sem four _ hrow a)
    refine (Period.principal_iff _).mpr ⟨u.act P z,fun g => ?_⟩
    change u.act (D.at c (band r hβ g)) (u.act P z) = u.act P z
    rw [path,u.act_mul,u.act_inv,u.act_mul]
    exact congrArg (u.act P) (hz g)

end Vertices

end LeanK6.Divisibility.BoundaryRigidity
end
