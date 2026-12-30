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

public import LeanK6.Rigidity.Cohomology.Primitives

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Exact comparison in degree one. Embed the sheaf into an injective
sheaf, write a cocycle as changes of local sections upstairs, and glue
their projections. Vanishing of the global connecting class is exactly
the assertion that the given changes are a coboundary downstairs.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 92000
set_option synthInstance.maxSize 3100
set_option maxRecDepth 4800

variable {X A : Type u} [TopologicalSpace X]
  {F I : Sh X} {U : A → Opens X} {c : Pair F U} (i : F ⟶ I)

theorem injective_represents [Injective I] (hc : Closed F U c) :
    ∃ v : ∀ a : A, Sec I (U a), Represents i v c := by
  let d : Pair I U := fun a b => i.hom.app (op (U a ⊓ U b)) (c a b)
  have hd : Closed I U d := by
    intro a b f V ha hb hf
    unfold d
    rw [res_map, res_map, res_map, ← map_add, hc a b f V ha hb hf]
  exact flabby_coboundary (injective_flabby I) hd

theorem glue_projections (cover : ⊤ ≤ iSup U)
    {v : ∀ a : A, Sec I (U a)} (hv : Represents i v c) :
    ∃ t : Global (cokernel i), ∀ a, (cokernel.π i).hom.app (op (U a)) (v a) =
      res (cokernel i) le_top t := by
  let w (a : A) := (cokernel.π i).hom.app (op (U a)) (v a)
  have hw : TopCat.Presheaf.IsCompatible (X := TopCat.of X) (cokernel i).obj U w := by
    intro a b
    change res (cokernel i) inf_le_left (w a) = res (cokernel i) inf_le_right (w b)
    unfold w
    rw [← sub_eq_zero, res_map, res_map, ← map_sub, ← hv]
    exact ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.app (op (U a ⊓ U b))) (cokernel.condition i)) (c a b)
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X)
    (C := AddCommGrpCat.{u}) (cokernel i : Sh X) U ⊤ (fun _ => homOfLE le_top) cover w hw
  exact ⟨t, fun a => (ht a).symm⟩

theorem coboundary_of_lift [Mono i] (t : Global (cokernel i))
    {v : ∀ a : A, Sec I (U a)}
    (ht : ∀ a, (cokernel.π i).hom.app (op (U a)) (v a) = res (cokernel i) le_top t)
    (hv : Represents i v c) (zero : boundary i t = 0) : Coboundary F U c := by
  obtain ⟨s, hs⟩ := (boundary_eq_zero_iff i t).mp zero
  have eqn (a : A) : (cokernel.π i).hom.app (op (U a)) (v a - res I le_top s) = 0 := by
    rw [map_sub, ← res_map, hs, ht, sub_self]
  have ex (a : A) : ∃ u : Sec F (U a), i.hom.app (op (U a)) u = v a - res I le_top s :=
    exact_sections (cokernelExact i) _ _ (eqn a)
  choose u hu using ex
  refine ⟨u, fun a b => ?_⟩
  apply mono_sections i
  rw [map_sub, ← res_map, ← res_map, hu, hu, hv]
  rw [map_sub, map_sub, res_res, res_res, sub_sub_sub_cancel_right]

theorem first_obstruction (cover : ⊤ ≤ iSup U) (hc : Closed F U c) :
    ∃ a : First F, a = 0 ↔ Coboundary F U c := by
  let f := Injective.ι F
  obtain ⟨v, hv⟩ := injective_represents f hc
  obtain ⟨t, ht⟩ := glue_projections f cover hv
  refine ⟨boundary f t, coboundary_of_lift f t ht hv, fun h => ?_⟩
  exact (boundary_eq_zero_iff f t).mpr (lift_of_coboundary f cover t ht hv h)

theorem coboundary_of_first (van : Subsingleton (First F))
    (cover : ⊤ ≤ iSup U) (hc : Closed F U c) : Coboundary F U c := by
  obtain ⟨a, ha⟩ := first_obstruction cover hc
  exact ha.mp (@Subsingleton.elim _ van a 0)

end LeanK6.PeriodMaps.Sphere.Geo.Derived
