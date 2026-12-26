# Revision verification

The conventional LR(k) implication and exclusion are kernel-checked in the four additional modules. The revised independent Challenge compiled against canonical Mathlib only, and the revised Solution compiled with all exact dependencies. All 31 exact target names match the configured comparison list, with only `propext`, `Classical.choice` and `Quot.sound` in every axiom report. See `audit-revision/`.

The full revised 31-target independent export comparison and external kernel verification remain pending. The complete pinned Palomar reusable workflow must run on the final commit before submission. The historical 30-target receipts below remain valid for previously approved commit `cf7c65304a5a1f5ddd4e5eb5fe44f953abc24c91`. No revised registry acceptance or independent-kernel pass is asserted.

## Historical 30-target local verification

Pinned Lean 4.36.0-rc2; Mathlib revision 69552756cd8a2d2d48763cf7279fd814d6a1224d.

The complete thirty-target Solution and Challenge build passed (6,637 jobs); the final documented Challenge also rebuilt successfully (6,314 jobs). Every one of the thirty Solution targets reports only the standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. The independent Challenge imports only canonical Mathlib and contains deliberate statement placeholders, not proof assumptions. The Solution does not import that module.

## Independent comparison

The exact separately compiled documented Challenge and Solution exports completed. The pinned Comparator passed the statement and axiom comparison and reached its kernel launch stage. The local bubblewrap sandbox could not create a NETLINK_ROUTE socket, preventing the combined invocation from launching external kernels. No sandbox workaround was attempted.

Each unchanged bundled kernel separately accepted the identical exact Solution export:

| Kernel | Direct exit code |
| --- | ---: |
| Lean checker | 0 |
| NanoDa | 0 |
| con-ron, verified mode | 0 |

Con-ron accepted 21,631 declarations in verified mode.

- Documented Challenge export SHA-256: `27593fe27f505b8a62b072fc7017b1a0101c3f19f9c3c18fec004f7bae80a925`.
- Solution export SHA-256: `405f4231d324d599b15f444205806b1bc8a78eb8671c33917b2da678e86e65f0`.

These local mechanical checks do not constitute official Palomar verification or editorial acceptance. The normal registry workflow independently performs those checks. See the exact receipts under `audit-final` and run `bash reproduce-exports.sh` with the pinned dependencies. No special exception is requested.
