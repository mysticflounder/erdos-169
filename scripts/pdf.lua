-- Pandoc filter for the PDF (see build-pdf.sh).
-- 1. Point relative links at the repository, so that they work in the PDF.
--    The base URL comes from the metadata field link-base.
-- 2. Move the first paragraph that starts with "Version " (the version and
--    date line of proof.md) to the title block, so the date has one source.
-- 3. Start each part (level-1 heading) after the first on a new page.
-- 4. Give wide tables column widths in proportion to their longest cells,
--    and each column room for its longest word, so that LaTeX wraps them
--    inside the margins.
local base

local function text_length(blocks)
  local s = pandoc.utils.stringify(blocks)
  return utf8.len(s) or #s
end

-- Length of the longest word (Str or Code element) in a cell.
local function word_length(blocks)
  local n = 0
  local function count(s) n = math.max(n, utf8.len(s) or #s) end
  pandoc.Blocks(blocks):walk({
    Str = function(el) count(el.text) end,
    Code = function(el) count(el.text) end,
  })
  return n
end

local function widen(tbl)
  local longest, word = {}, {}
  for i = 1, #tbl.colspecs do longest[i] = 1; word[i] = 1 end
  local function scan(rows)
    for _, row in ipairs(rows) do
      for i, cell in ipairs(row.cells) do
        if longest[i] then
          longest[i] = math.max(longest[i], text_length(cell.contents))
          word[i] = math.max(word[i], word_length(cell.contents))
        end
      end
    end
  end
  scan(tbl.head.rows)
  for _, body in ipairs(tbl.bodies) do scan(body.body) end
  -- A column is at least wide enough for its longest word, with some room.
  for i = 1, #longest do
    longest[i] = math.max(longest[i], 1.6 * word[i])
  end
  local total = 0
  for _, l in ipairs(longest) do total = total + l end
  if total > 90 then
    for i, spec in ipairs(tbl.colspecs) do
      tbl.colspecs[i] = { spec[1], longest[i] / total }
    end
  end
  return tbl
end

local function is_version_line(block)
  return block.t == 'Para'
    and pandoc.utils.stringify(block):sub(1, 8) == 'Version '
end

return {
  {
    Meta = function(meta)
      base = pandoc.utils.stringify(meta['link-base'])
    end,
  },
  {
    Link = function(link)
      local target = link.target
      local has_scheme = target:match('^%a[%w+.-]*:') ~= nil
      if not has_scheme and target:sub(1, 1) ~= '#' then
        link.target = base .. target
      end
      return link
    end,
    Table = widen,
  },
  {
    Pandoc = function(doc)
      local blocks = pandoc.Blocks({})
      local found_version, seen_part = false, false
      for _, block in ipairs(doc.blocks) do
        if not found_version and is_version_line(block) then
          doc.meta.date = pandoc.Inlines(block.content)
          found_version = true
        else
          if block.t == 'Header' and block.level == 1 then
            if seen_part then
              blocks:insert(pandoc.RawBlock('latex', '\\clearpage'))
            end
            seen_part = true
          end
          blocks:insert(block)
        end
      end
      doc.blocks = blocks
      return doc
    end,
  },
}
