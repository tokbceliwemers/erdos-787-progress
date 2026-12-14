# Permanent instructions for Erdős #787 research agents

_Installed 2026-12-14 at Phase 3 integration. This file is the canonical
agent instruction set for this repository._

## Objective and honesty rules

- Ultimate objective: solve Erdős #787. The 1/13 lower bound is proved and
  frozen (`erdos-787-1-13-release*`); never modify those releases, their
  archives, or the submitted proof. No publishing/pushing/sending without
  explicit human approval.
- Distinguish always: **proved (Lean-checked) / proved on paper /
  conditional (named hypotheses) / numerical evidence / inconclusive /
  refuted**. A timeout is not a refutation; a heuristic bound is not a proof.
- Never introduce `sorry`/`admit`/extra axioms; never weaken a theorem
  statement to make verification pass; report exact obstructions.

## Recording experiments (mandatory)

- One note per experiment using `experiments/EXPERIMENT-TEMPLATE.md`
  (stable ID `YYYY-MM-DD-track-name-01`), filed in your track folder
  (`experiments/audit/`, `experiments/construction/`, or a new track folder).
- Record: exact claim + quantifiers + hypotheses (arbitrary hosts vs
  intervals/restricted families), method, reproduce commands with tool
  versions/seeds/parameters, verdict, evidence paths with SHA-256,
  what failed and why (precise step), retention/regeneration notes.
- Register every experiment in `experiments/INDEX.md`
  (ID | track | question | verdict | evidence path | next step),
  including **failed, conditional and refuted** approaches.
- Preserve counterexamples, certificates, witnesses and minimal reproducers
  byte-for-byte, even when the approach fails. A note never replaces
  unique evidence.

## Avoiding repetition

- Before starting a direction, consult `experiments/INDEX.md` and
  `PROOF_STATUS.md`. **Refuted approaches** (e.g. energy/max-multiplicity
  decay naively iterated, whole-block correlated thinning, periodic/residue
  thinning for odd modulus — see registry) must not be repeated without
  genuinely new evidence; cite the prior refutation when revisiting.
- If a result depends on a named hypothesis, keep the hypothesis explicit
  in the statement — no hidden assumptions, no vacuous implications.

## Storage hygiene

- Keep experiments in your track folder; do not write into other tracks,
  the frozen releases, or the repository root without coordination.
- Temporary build outputs (`.lake/build`, oleans, caches) are reproducible:
  after verification, they may be proposed for cleanup — but deletion
  requires explicit approval of the exact paths. Never blanket-delete
  `.lake`, caches, or Temp directories.
- One canonical repository (`erdos-787-progress`); private material
  (review packets, personal indexes) stays outside Git. Preserve upstream
  attribution (Uyar PR #67851 Apache-2.0, Beker, Sanders, Kelley–Meka,
  Zhi) in every file that uses inherited material.

## Verification

- Lean work: pinned toolchain from `lean-toolchain`; check `#print axioms`
  (only `propext`, `Classical.choice`, `Quot.sound` permitted); record
  commands, exit codes and timings in the experiment note.
- Label every run accurately (fresh vs reused staging, parallel vs
  sequential fallback, cached vs from-source dependencies). Never describe
  a resumed/reused run as a virgin single-shot run.
