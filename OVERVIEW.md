# BKT estimate

## Formalization Goal

完成论文形式化 Jean Bourgain, Nets Katz, Terence Tao, A Sum-Product Estimate in Finite Fields, and Applications, GAFA, 14 (2004), 27–57.

## Project Layout

- `OVERVIEW.md`: High-level project overview and roadmap.
- `docs/`: Reference papers and mathematical notes.
- `src/Specs/`: Shared formal definitions and interface specifications (immutable once published).
- `src/Targets/<CardCode>.lean`: Locked verification targets bound to each card.
- `src/Impl/`: Implementation and proof modules owned by cards.
- `notes/<CardCode>.tex`: Per-card mathematical proof notes.
- `test/Test/AxiomAudit.lean`: Auto-generated explicit axiom audit script.

**重要说明**：拆卡应当按照论文内容拆卡