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

public import LeanK6.Moduli.MarkedSpheres.SplitRoots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (p : Labelled t r) (q : Labelled s r)
  (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

def firstRoot (g : Automorphisms p) : Phase r :=
  (rootCharacters ht p g).1 (some ⟨a,J.mark⟩)

def branches (u : Automorphisms (J.glue p q)) (z : Phase r) :
    Automorphisms p × Automorphisms q :=
  let h := reconstruct_graft J p q
  let E := rootCharacters hn (J.glue p q) u
  ((rootCharacters ht p).symm (Matches.left h E z),
    (rootCharacters hs q).symm (Matches.right h ht hs E z))

theorem branches_first (u : Automorphisms (J.glue p q)) (z : Phase r) :
    firstRoot J p ht (branches J p q ht hs hn u z).1 = z := by
  simp only [firstRoot,branches,MulEquiv.apply_symm_apply,Matches.left_seam]

theorem branches_glue (u : Automorphisms (J.glue p q)) (z : Phase r) :
    glueAutomorphisms J p q (branches J p q ht hs hn u z) = u := by
  apply (rootCharacters hn (J.glue p q)).injective
  obtain ⟨g,k,e⟩ : ∃ g k, branches J p q ht hs hn u z = (g,k) := ⟨_,_,rfl⟩
  rw [e]
  refine (labelled_glue_roots J ht hs hn g k).single ?_
  have l := (congrArg Prod.fst e).symm
  have b := (congrArg Prod.snd e).symm
  dsimp only [branches] at l b
  rw [l,b,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact Matches.split _ _ _ _ _

theorem branches_merge (u : Automorphisms p × Automorphisms q) :
    branches J p q ht hs hn (glueAutomorphisms J p q u) (firstRoot J p ht u.1) = u := by
  have e := labelled_glue_roots J ht hs hn u.1 u.2
  simp only [branches,firstRoot,e.recover_left,e.recover_right,MulEquiv.symm_apply_apply,
    Prod.mk.eta]

def branchEquiv :
    Automorphisms p × Automorphisms q ≃* Automorphisms (J.glue p q) × Phase r where
  toFun u := (glueAutomorphisms J p q u,firstRoot J p ht u.1)
  invFun w := branches J p q ht hs hn w.1 w.2
  left_inv := branches_merge J p q ht hs hn
  right_inv _ := Prod.ext (branches_glue J p q ht hs hn _ _) (branches_first J p q ht hs hn _ _)
  map_mul' x y := Prod.ext (map_mul (glueAutomorphisms J p q) x y) (by
    change (rootCharacters ht p (x.1 * y.1)).1 (some ⟨a,J.mark⟩) = _
    rw [map_mul]
    rfl)

end LeanK6.Divisibility.Moduli
end
