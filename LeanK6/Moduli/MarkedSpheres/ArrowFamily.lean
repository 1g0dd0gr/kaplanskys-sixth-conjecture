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

public import LeanK6.Moduli.MarkedSpheres.LiftFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve
variable {Y : Type*} [TopologicalSpace Y] [NeZero r] (hm : 2 ≤ m)
variable {C D : Tree m} {x y : Y → Stable m r} (a : ∀ u, x u ∈ C.vicinity) (b : ∀ u, y u ∈ D.vicinity)
variable (f : ∀ u, Arrow hm (standard (a u)) (standard (b u)))

def Match (u : Y) (g : Gauge m r) : Prop :=
  rotate g (y u) = x u ∧ ∀ i, rescale hm D C (x u) i * (weightAt hm D g i).val.val = (f u).scale i

omit [TopologicalSpace Y] in
theorem unique_match (u : Y) : ∃! g, Match hm a b f u g := by
  obtain ⟨g,e,h⟩ := lift_surjective hm (a u) (b u) (f u)
  refine ⟨g,⟨e,fun i => congrArg (fun w => w.scale i) h⟩,fun t ht => ?_⟩
  exact lift_unique hm (a u) (b u) ht.1 e ((Arrow.ext ht.2).trans h.symm)

theorem family_match_closed (hx : Continuous x) (hy : Continuous y)
    (hf : ∀ i, Continuous fun u => (f u).scale i) (g : Gauge m r) :
    IsClosed {u | Match hm a b f u g} := by
  have inD (u : Y) : x u ∈ D.vicinity :=
    Tree.mem_locus.mp ((show forget (y u) = forget (x u) from (f u).eq) ▸ Tree.mem_locus.mpr (b u))
  have t (i) : Continuous fun u => rescale hm D C (x u) i :=
    continuous_iff_continuousAt.mpr fun u =>
      (rescale_continuous hm (inD u) (a u) i).comp (f:=x) hx.continuousAt
  unfold Match
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_eq ((continuous_const_smul g).comp hy) hx).inter
    (isClosed_iInter fun i => isClosed_eq ((t i).mul continuous_const) (hf i))

theorem family_match (hx : Continuous x) (hy : Continuous y)
    (hf : ∀ i, Continuous fun u => (f u).scale i) :
    ∃! g : Y → Gauge m r, IsLocallyConstant g ∧ ∀ u, Match hm a b f u (g u) := by
  choose g hg using fun u => (unique_match hm a b f u).exists
  refine ⟨g,⟨?_,hg⟩,fun t ht =>
    funext fun u => (unique_match hm a b f u).unique (ht.2 u) (hg u)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have local_test (t : Gauge m r) : ∀ᶠ v in 𝓝 u, Match hm a b f v t → t = g u := by
    by_cases e : t = g u
    · exact Eventually.of_forall fun _ _ => e
    have ne : ¬ Match hm a b f u t :=
      fun h => e ((unique_match hm a b f u).unique h (hg u))
    filter_upwards [(family_match_closed hm a b f hx hy hf t).isOpen_compl.mem_nhds ne] with v hv
    exact fun h => False.elim (hv h)
  filter_upwards [eventually_all.mpr local_test] with v hv
  exact hv _ (hg v)

end RootCurve

end LeanK6.Divisibility.Moduli
end
