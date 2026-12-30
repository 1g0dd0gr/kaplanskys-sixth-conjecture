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

public import LeanK6.Moduli.NormalizedBoundary.Product
public import LeanK6.Moduli.RootStacks.IntegralCoordinates.Branches

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Slice
open Normalization Moduli Moduli.Tree
open scoped Classical

variable {m r : ℕ} {T : Tree m} {S : Type} [CommRing S] [Algebra ℂ S]

structure Lifts (x : Slice T r S) where
  val : Normalized (seamIdeal T r) →+* S
  property : val.comp (Normalization.restrict (seamIdeal T r)) = x.eval.toRingHom

theorem Lifts.ext_val {x : Slice T r S} {p q : Lifts x} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  congr

abbrev Selection (x : Slice T r S) :=
  {e : Components (Cut m) S // ∀ D, e.val D * x.sectionVal (.inr D) = 0}

def splitLifts (x : Slice T r S) :
    Lifts x ≃ Pieces.Over (seamIdeal T r) x.eval.toRingHom where
  toFun g := ⟨g.val.comp (normalization T r).symm.toRingHom,by
    apply RingHom.ext
    intro a
    change g.val ((normalization T r).symm (Pieces.diagonal (seamIdeal T r) a)) = _
    have k : Pieces.diagonal (seamIdeal T r) a =
        normalization T r (Normalization.restrict (seamIdeal T r) a) :=
      (normalization_apply T r a).symm
    rw [k,RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun g.property a⟩
  invFun g := ⟨g.val.comp (normalization T r).toRingHom,by
    apply RingHom.ext
    intro a
    change g.val (normalization T r (Normalization.restrict (seamIdeal T r) a)) = _
    rw [normalization_apply]
    exact DFunLike.congr_fun g.property a⟩
  left_inv g := by
    apply Lifts.ext_val
    apply RingHom.ext
    intro a
    change g.val ((normalization T r).symm (normalization T r a)) = g.val a
    rw [RingEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    change g.val (normalization T r ((normalization T r).symm a)) = g.val a
    rw [RingEquiv.apply_symm_apply]

theorem selection_iff (x : Slice T r S) (e : Components (Cut m) S) :
    (∀ D, ∀ a ∈ seamIdeal T r D, e.val D * x.eval.toRingHom a = 0) ↔
      ∀ D, e.val D * x.sectionVal (.inr D) = 0 := by
  constructor
  · intro h D
    rw [← evaluate_section]
    exact h D _ (cut_zero T r D)
  intro h D a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  change e.val D * x.eval ((universal T r).sectionVal (.inr D) * b) = 0
  rw [map_mul,evaluate_section,← mul_assoc,h,zero_mul]

def selections (x : Slice T r S) :
    Pieces.Admissible (seamIdeal T r) x.eval.toRingHom ≃ Selection x where
  toFun e := ⟨e.val,(selection_iff x e.val).mp e.property⟩
  invFun e := ⟨e.val,(selection_iff x e.val).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def normalizedPoints (x : Slice T r S) : Lifts x ≃ Selection x :=
  ((splitLifts x).trans (Pieces.points _ _)).trans (selections x)

namespace Lifts

variable {x : Slice T r S}

def components (p : Lifts x) : Components (Cut m) S := (normalizedPoints x p).val

theorem components_apply (p : Lifts x) (D : Cut m) :
    p.components.val D = p.val ((normalization T r).symm (Pieces.delta (seamIdeal T r) D)) :=
  rfl

theorem equation (p : Lifts x) (D : Cut m) :
    p.components.val D * x.sectionVal (.inr D) = 0 :=
  (normalizedPoints x p).property D

theorem components_inverse (e : Selection x) :
    ((normalizedPoints x).symm e).components = e.val :=
  congrArg Subtype.val ((normalizedPoints x).apply_symm_apply e)

theorem assemble (e : Selection x) (b : Normalized (seamIdeal T r)) (u : Cut m → Ring T r)
    (hu : ∀ D, Ideal.Quotient.mk (seamIdeal T r D) (u D) = branchMap T r D b) :
    ((normalizedPoints x).symm e).val b = ∑ D, e.val.val D * x.eval (u D) :=
  Pieces.assemble_apply _ _ ((selections x).symm e) (normalization T r b) u hu

theorem ext {p q : Lifts x} (h : p.components = q.components) : p = q :=
  (normalizedPoints x).injective (Subtype.ext h)

theorem component_iff (p : Lifts x) (D : Cut m) :
    p.components = Components.oneAt S D ↔
      RingHom.ker (branchMap T r D) ≤ RingHom.ker p.val := by
  change Pieces.components _ (splitLifts x p).val = _ ↔ _
  rw [Pieces.components_eq_oneAt_iff]
  constructor
  · intro h b hb
    have k := h (normalization T r b) hb
    change p.val ((normalization T r).symm (normalization T r b)) = 0 at k
    rw [RingEquiv.symm_apply_apply] at k
    exact k
  intro h a ha
  apply h (x:=(normalization T r).symm a)
  change normalization T r ((normalization T r).symm a) D = 0
  rw [RingEquiv.apply_symm_apply,ha]

theorem unique_branch [IsDomain S] (p : Lifts x) :
    ∃! D : Cut m, RingHom.ker (branchMap T r D) ≤ RingHom.ker p.val := by
  simp only [← component_iff]
  exact p.components.existsUnique_oneAt

end Lifts

theorem branch_lifts (D : Cut m) (x : Slice T r S) :
    OnBranch D x ↔ ∃ p : Lifts x, p.components = Components.oneAt S D := by
  constructor
  · rintro ⟨g,⟨hg,h⟩,_⟩
    exact ⟨⟨g,hg⟩,(Lifts.component_iff _ D).mpr h⟩
  rintro ⟨p,h⟩
  refine ⟨p.val,⟨p.property,(p.component_iff D).mp h⟩,fun g hg => ?_⟩
  let q : Lifts x := ⟨g,hg.1⟩
  exact congrArg Lifts.val (Lifts.ext (((q.component_iff D).mpr hg.2).trans h.symm))

end LeanK6.Divisibility.RootAlgebra.Slice
end
